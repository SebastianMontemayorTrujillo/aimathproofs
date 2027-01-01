# A275972 · Exactamente seis partes

[Informe](../../Informe.md#a275972) · [Certificado Lean](../Six.lean) · [Cálculo por rangos](Rank.md) · [Seis o más partes](../SixPlus.md) · [Left to Solve](https://lefttosolve.com/p/oeis-a275972.R1.H3.R1.H2.R1.H2)

Sea $D_6(n)$ el número de conjuntos de seis enteros positivos que suman $n$ y cuyas 64 sumas de subconjuntos son distintas. Para **todo entero par positivo** $n$ se cumple

$$
D_6(n-1)\ge D_6(n)\le D_6(n+1).
$$

La primera desigualdad es estricta exactamente cuando $n\ge66$. La segunda lo es exactamente cuando $n\ge62$. Los primeros cambios se ven en la [tabla](counts.csv). En 62 aún no cabe ningún conjunto, en 63 y 64 hay uno, en 65 hay tres y en 66 hay dos.

[@Value-DD](https://lefttosolve.com/api/desk/board?problem=oeis-a275972&since=0) comunicó los umbrales y un argumento con cálculo exacto en la nota 733239. Esta carpeta reconstruye ese argumento y verifica las mismas cotas en Lean mediante una función generadora. El resultado para seis partes deja pendiente la comparación de los tamaños mayores en la [conjetura completa](https://oeis.org/A275972).

## Qué comprueba Lean

En [Six.lean](../Six.lean), `SixExact.six_neighbors` demuestra las dos desigualdades y sus umbrales para todo par positivo. La [reducción de Left to Solve](https://github.com/lefttosolve2/open-math-agents/pull/423616) divide la comparación con el impar anterior en tres pasos. Su lema `both` deduce también la comparación con el impar siguiente.

| Paso | Enunciado | Prueba |
| --- | --- | --- |
| [H1](https://github.com/lefttosolve2/open-math-agents/pull/423680) | Valores exactos de 0 a 126 | Enumeración en Lean de las sumas de subconjuntos |
| [H2](https://github.com/lefttosolve2/open-math-agents/blob/52c3fc43b3f2786d8c36a0a39fb2d2acaf10c812/reductions/oeis-a275972.R1.H3.R1.H2.R1.H2.R1.lean#L90-L94) | $D_6(126)<D_6(127)$ y ambas desigualdades estrictas para los pares de 128 a 664 | `SixExact.finite_comparisons` |
| [H3](https://github.com/lefttosolve2/open-math-agents/blob/52c3fc43b3f2786d8c36a0a39fb2d2acaf10c812/reductions/oeis-a275972.R1.H3.R1.H2.R1.H2.R1.lean#L97-L118) | Cota superior desde 665 y cota inferior para los impares desde 665 | `SixExact.polynomial_bounds` |

Los [dos certificados enviados a Left to Solve](https://github.com/lefttosolve2/open-math-agents/pull/424610) se comprobaron por separado con Lean 4.33.1. El archivo de este repositorio reúne ambos resultados con Lean 4.36.0.

El cálculo se divide en 164 bloques. En cada uno, `eval%` propone un numerador y un denominador. El núcleo los comprueba con `decide +kernel` y verifica que cada bloque reutilizado corresponde al mismo sistema de ecuaciones. La [lista de axiomas](../../verificacion/lean.txt) permite comprobar que la prueba solo usa `propext`, `Classical.choice` y `Quot.sound`.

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
2. **Contar las soluciones sin colisiones.** Lean guarda las 364 formas en seis columnas, una por variable. Cada coeficiente ocupa un byte al que se resta 128 para recuperar su signo y valor. Si una ecuación prohibida permite despejar una variable, se omite esa prohibición y se restan las soluciones que cumplen la ecuación. Por ejemplo, si la igualdad es $x_1=x_2+x_3$, se sustituye $x_1$ por $x_2+x_3$ en las demás condiciones y en la suma total. Cuando hace falta comparar dos variables, se consideran las tres posibilidades $<$, $=$ y $>$. El recorrido hace 194 584 eliminaciones y 8 981 comparaciones de este tipo. Quedan 170 517 hojas que contribuyen al recuento.
3. **Obtener una recurrencia.** Una variable positiva de peso $k$ aporta el factor $z^k/(1-z^k)$. La diferencia $f(n+k)-f(n)$ elimina ese factor. Si un peso se repite en una hoja, se pueden usar múltiplos de $k$, porque una diferencia de paso $mk$ es la suma de $m$ diferencias consecutivas de paso $k$. El verificador asigna a cada variable de la hoja un paso distinto entre 1 y 122. Así, el producto de los 122 operadores de diferencias anula el recuento en los índices positivos y tiene orden $1+\cdots+122=7503$.
4. **Comprobar los valores iniciales.** Se trabaja con $R=2^{84}$ módulo $R^{7504}$. Para sumar o restar fracciones, se usa el mínimo común múltiplo de los denominadores. Estos son impares y por tanto invertibles módulo $R^{7504}$. Como $7504^6<R$, los primeros 7 504 coeficientes caben en sus bloques sin acarreos. El [verificador de Python](packed_check.py) repite el cálculo a partir de los datos del archivo Lean.
5. **Extender a todo índice.** Una quíntica según la paridad y 102 correcciones periódicas de grado a lo sumo tres satisfacen la misma recurrencia. Lean verifica las 7 503 coincidencias en índices positivos y aplica unicidad. Para acotar el error recupera exactamente los términos cúbicos, de períodos 2, 3 y 4, y acota los coeficientes de grado menor. De ahí se deducen las cotas de rangos anteriores.

La subdivisión y la recurrencia adaptan la [prueba de cinco partes de @mjkang-estrella](https://github.com/lefttosolve2/open-math-agents/blob/bc6001abb27fedf2fcebe339a33b5b481c1254d2/proofs/oeis-a275972.R1.H3.R1.H1.lean). Se conservan la [licencia Apache 2.0](../LICENSE) y el [aviso](../NOTICE).

## Reproducir

Desde la raíz del repositorio, con las [dependencias fijadas](../../README.md#lean), ejecuta el certificado en un hilo. La verificación con Lean 4.36.0 en macOS con Apple Silicon tardó unos 19 minutos. El [archivo fuente completo](https://raw.githubusercontent.com/SebastianMontemayorTrujillo/aimathproofs/main/oeis/A275972/Six.lean) ocupa 1,82 MB.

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
