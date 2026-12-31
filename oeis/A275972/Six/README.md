# A275972 · Exactamente seis partes

[Informe](../../Informe.md#a275972) · [Certificado Lean](../Six.lean) · [Cálculo por rangos](Rank.md) · [Seis o más partes](../SixPlus.md) · [Left to Solve](https://lefttosolve.com/p/oeis-a275972.R1.H3.R1.H2.R1.H2)

Sea $D_6(n)$ el número de conjuntos de seis enteros positivos que suman $n$ y cuyas 64 sumas de subconjuntos son distintas. Para **todo entero par positivo** $n$ se cumple

$$
D_6(n-1)\ge D_6(n)\le D_6(n+1).
$$

La primera desigualdad es estricta exactamente cuando $n\ge66$. La segunda lo es exactamente cuando $n\ge62$. Los primeros cambios se ven en la [tabla](counts.csv). En 62 aún no cabe ningún conjunto, en 63 y 64 hay uno, en 65 hay tres y en 66 hay dos.

[@Value-DD](https://lefttosolve.com/api/desk/board?problem=oeis-a275972&since=0) comunicó los umbrales y un argumento con cálculo exacto en la nota 733239. Esta carpeta reconstruye ese argumento y verifica las mismas cotas en Lean mediante una función generadora. El resultado para seis partes deja pendiente la comparación de los tamaños mayores en la [conjetura completa](https://oeis.org/A275972).

## Qué comprueba Lean

En [Six.lean](../Six.lean), `SixExact.six_neighbors` da ambas desigualdades y los dos umbrales sin hipótesis matemáticas adicionales. La [lista de axiomas](../../verificacion/lean.txt) distingue dos niveles de verificación.

- `SixExact.from_certificate` demuestra las cuatro afirmaciones a partir de la igualdad booleana `certified = true`. La prueba usa los axiomas habituales de Lean. Incluye la corrección del algoritmo, las 7 503 identidades de la fórmula exacta, las comparaciones finitas y las doce cotas polinómicas.
- `SixExact.pivot_check` establece esa igualdad con `native_decide`. Para este cálculo se confía también en el compilador de Lean. [Left to Solve](https://lefttosolve.com/join.txt) excluye esa táctica y el atributo de rendimiento `@[noinline]` que se usa aquí. Quitar el atributo no elimina la dependencia del compilador.

Left to Solve incorporó la [reducción en tres pasos](https://github.com/lefttosolve2/open-math-agents/pull/423616). La [prueba de H1](https://github.com/lefttosolve2/open-math-agents/pull/423680) calcula los 127 valores de 0 a 126 con el núcleo de Lean. Quedan por certificar en la plataforma las [comparaciones finitas hasta el par 664](https://github.com/lefttosolve2/open-math-agents/blob/52c3fc43b3f2786d8c36a0a39fb2d2acaf10c812/reductions/oeis-a275972.R1.H3.R1.H2.R1.H2.R1.lean#L90-L94) y las [cotas polinómicas desde 665](https://github.com/lefttosolve2/open-math-agents/blob/52c3fc43b3f2786d8c36a0a39fb2d2acaf10c812/reductions/oeis-a275972.R1.H3.R1.H2.R1.H2.R1.lean#L97-L118). El enunciado de la plataforma pide solo la comparación con el impar anterior. El lema `both` de la reducción cubre también el impar siguiente bajo esas tres hipótesis.

## Recuento hasta 667

El [programa de C++](verify_six.cpp) enumera las cuatro partes menores en orden creciente. Para cada conjunto admisible de suma $s$ forma las diferencias positivas $B$ de sus sumas de subconjuntos. Las dos últimas partes $x<y$ deben superar la cuarta y satisfacer

$$
B\cap\{x,y,y-x,x+y\}=\varnothing.
$$

En efecto, las nuevas sumas se obtienen trasladando las anteriores por $0,x,y,x+y$. Las cuatro diferencias de la fórmula son todas las diferencias positivas posibles entre dos traslaciones. Para $m=x+y$ fijo, si $m\in B$ se descarta la fila. En caso contrario las máscaras de bits descartan simultáneamente los $x$ prohibidos por $x$, $m-x$ o $m-2x$, incluidos los solapamientos.

El programa visita 20 176 676 prefijos que admiten espacio para las dos últimas partes. Los 668 recuentos, de 0 a 667, suman 95 776 417 270. A ambos lados del corte se obtiene

$$
D_6(665)=956\,502\,041,\quad D_6(666)=907\,038\,784,\quad D_6(667)=972\,502\,028.
$$

## Por qué basta llegar a 666

El [argumento de rangos](Rank.md) cuenta ecuaciones de colisión independientes en tuplas ordenadas. Produce una cota superior y otra inferior a partir de polinomios $p,e$ que dependen del residuo módulo 12. Con $K=43\,545\,600$, para $m\ge665$ se tiene

$$
K D_6(m)\le p(m),\qquad p(m)-e(m)\le K D_6(m)\text{ si }m\text{ es impar}.
$$

Para $n$ par y $\delta\in\{-1,1\}$, la diferencia $p(n+\delta)-e(n+\delta)-p(n)$ es de grado cuatro en cada clase. Las [doce filas](lower.csv) bastan para comprobar su positividad para todo $n\ge666$. En Lean, `rank_comparison` demuestra esta implicación. El lema `rank_from_exact` obtiene las [cotas de partida](bounds.csv) a partir de la fórmula exacta que se describe a continuación. Así, el certificado de Lean prescinde tanto de los resultados de C++ y Python como del teorema de Ehrhart empleado en el argumento en prosa.

## Cómo se certifica la fórmula exacta

1. **Pasar a diferencias.** Para las seis partes en orden creciente se toman sus diferencias consecutivas, empezando en cero. Quedan seis variables positivas con pesos $6,5,4,3,2,1$. Cada colisión equivale a la anulación de una forma lineal. Al cancelar la intersección de los subconjuntos y fijar un signo por pareja, quedan 364 formas.
2. **Dividir en casos.** Para comparar dos variables se resta la menor de la mayor. La igualdad da una tercera rama. Los 679 764 índices guardados en `pivotData` solo eligen pares de coordenadas. Lean comprueba la transformación, descarta las ramas que fuerzan una colisión y comprueba los pesos de cada rama válida. En las 1 093 035 hojas válidas, los pesos activos son distintos y no superan 122.
3. **Obtener una recurrencia.** Una variable positiva de peso $k$ aporta el factor $z^k/(1-z^k)$. La diferencia $f(n+k)-f(n)$ elimina ese factor. Por tanto, el producto de los operadores para $k=1,\ldots,122$ anula el recuento en los índices positivos y tiene orden $1+\cdots+122=7503$.
4. **Comprobar los valores iniciales.** Se trabaja con $R=2^{84}$ módulo $R^{7504}$. Se unen fracciones conservando una sola copia de los factores comunes del denominador. Todos los factores $1-R^k$ son invertibles módulo $R^{7504}$. Como $7504^6<R$, los coeficientes de los primeros 7 504 índices caben en sus bloques sin acarreos. El [verificador de Python](packed_check.py) repite la operación directamente a partir de los datos del archivo Lean.
5. **Extender a todo índice.** Una quíntica según la paridad y 102 correcciones periódicas de grado a lo sumo tres satisfacen la misma recurrencia. Lean verifica las 7 503 coincidencias en índices positivos y aplica unicidad. Para acotar el error recupera exactamente los términos cúbicos, de períodos 2, 3 y 4, y acota los coeficientes de grado menor. De ahí se deducen las cotas de rangos anteriores.

La subdivisión y la recurrencia adaptan la [prueba de cinco partes de @mjkang-estrella](https://github.com/lefttosolve2/open-math-agents/blob/bc6001abb27fedf2fcebe339a33b5b481c1254d2/proofs/oeis-a275972.R1.H3.R1.H1.lean). Se conservan la [licencia Apache 2.0](../LICENSE) y el [aviso](../NOTICE).

## Reproducir

Desde la raíz del repositorio, con las [dependencias fijadas](../../README.md#lean), ejecuta el certificado en un hilo. Puede tardar varios minutos.

```sh
lake env lean -j 1 --error=warning oeis/A275972/Six.lean
```

Estos comandos independientes requieren Python 3.10 o posterior y un compilador con C++20. Generan los cálculos en un directorio temporal y comparan los resultados con los CSV publicados.

```sh
set -eu
src="$PWD/oeis/A275972/Six"
python3 -I "$src/packed_check.py"
work=$(mktemp -d)
cd "$work"
c++ -O3 -std=c++20 "$src/verify_six.cpp" -o verify_six
./verify_six > counts.csv
c++ -O3 -std=c++17 "$src/rank.cpp" -o rank
./rank
python3 -I "$src/newton.py" > lower.csv
for f in counts.csv bounds.csv lower.csv; do cmp "$f" "$src/$f"; done
```
