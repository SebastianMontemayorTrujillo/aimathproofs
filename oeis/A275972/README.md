# A275972 · El caso de cinco partes

[Informe de la colección](../Informe.md#a275972) · [Certificado Lean](../A275972.lean) · [Cálculo exacto](verify_five.py)

Sea $D_5(n)$ el número de conjuntos de cinco enteros positivos que suman $n$ y cuyos 32 subconjuntos tienen sumas distintas. Para todo **n par positivo** se cumple

$$
D_5(n)\le D_5(n-1),\qquad D_5(n)\le D_5(n+1).
$$

A la izquierda hay igualdad exactamente para $n\le32$ y a la derecha para $n\le28$. Por ejemplo, $D_5(31)=D_5(32)=1$ y $D_5(33)=3$. Para $n<31$ ni siquiera caben 32 sumas distintas en el intervalo de $0$ a $n$.

[OEIS A275972](https://oeis.org/A275972) suma las contribuciones de **todos** los tamaños. La conjetura afirma que $a(n)<a(n+1)$ exactamente cuando $n$ es par positivo. Para comparar cada total par con el impar anterior, el [paso H2](https://lefttosolve.com/p/oeis-a275972.R1.H3.R1.H2) pide la desigualdad correspondiente para el total de las particiones de seis o más partes. La [prueba para exactamente seis partes](Six/README.md) y el [resultado uniforme cerca del mínimo](SixPlus.md) precisan los avances posteriores.

**Antecedentes.** [@Value-DD](https://lefttosolve.com/api/desk/board?problem=oeis-a275972&since=0) comunicó ambos umbrales en la nota 609438 del 30 de noviembre de 2026. La [reducción de @sashaMSU](https://github.com/lefttosolve2/open-math-agents/blob/3d5fb02ccc964eccf5753b5ace82432bd1cc5ed2/reductions/oeis-a275972.R1.H3.R1.lean#L71-L88) fijó la tabla inicial y los polinomios del [paso H1](https://lefttosolve.com/p/oeis-a275972.R1.H3.R1.H1). Left to Solve incorporó la [prueba de @mjkang-estrella](https://github.com/lefttosolve2/open-math-agents/blob/bc6001abb27fedf2fcebe339a33b5b481c1254d2/proofs/oeis-a275972.R1.H3.R1.H1.lean) el [27 de diciembre de 2026, registro 153787](https://github.com/lefttosolve2/open-math-agents/commit/bc6001abb27fedf2fcebe339a33b5b481c1254d2).

Esta versión adapta esa prueba a Lean 4.36.0. Comparte las ramas idénticas del cálculo y combina términos periódicos para reducir el margen de error. El código adaptado conserva la [licencia Apache 2.0](LICENSE) y los [avisos de atribución](NOTICE) del original.

La [prueba más corta incorporada por Left to Solve](https://github.com/lefttosolve2/open-math-agents/pull/423199) usa el [archivo para Lean 4.33.1](https://github.com/SebastianMontemayorTrujillo/open-math-agents/blob/9749e66d06c95b605085ab44b41e9013d31da5cf/proofs/oeis-a275972.R1.H3.R1.H1.lean). El verificador oficial ejecutado localmente aceptó el enunciado exacto de H1. La herramienta `prooflen.py` contó 45 079 caracteres frente a los 51 068 del original, una reducción del 11,7 %. El crédito por la primera prueba corresponde a @mjkang-estrella.

## Qué comprueba Lean

- Para cualquier número de partes $k$ y cualquier total $n$, `count_eq_search` demuestra que la enumeración con máscaras de bits cuenta exactamente los conjuntos definidos por la OEIS. Cada bit activo representa una suma alcanzable. Al agregar una parte, las sumas anteriores y sus traslaciones deben ser disjuntas.
- `five_through_81` y `a_through_81` verifican los 82 valores de cada tabla mediante el núcleo de Lean. Para el total sin restricción de tamaño, `parts_by_size` permite detener la suma antes de siete partes, pues $2^7>81+1$.
- `through_80` prueba la equivalencia original para $0\le n\le80$, incluido el caso de la partición vacía. Por ejemplo, $a(80)=5915$ y $a(81)=7637$. [Tabla de OEIS](https://oeis.org/A275972/b275972.txt)
- `five_estimate` prueba la cota reforzada para **todo** $n\ge81$ y `five_estimate_H1` deduce la cota original de H1. Junto con la tabla inicial, esto cubre las dos ramas de H1.
- `five_neighbors_unconditional` aplica `five_neighbors` con la cota ya demostrada. Ambas desigualdades y sus umbrales se siguen en Lean sin depender del programa de Python.

## La estimación

Para $n\ge81$, ponemos $x=n-81$ y tomamos el polinomio de la paridad de $n$.

$$
\begin{aligned}
P_0(x)&=2x^4+443x^3+36700x^2+1350000x+18600000,\\
P_1(x)&=2x^4+478x^3+42400x^2+1660000x+24100000.
\end{aligned}
$$

La cota que prueba Lean es

$$
\left|5760 D_5(n)-P_{n\bmod2}(x)\right|
\le 280x^2+29000x+1300000
\le 400x^2+50000x+1800000.
$$

La última expresión es el margen permitido por H1. En $n=81$, por ejemplo, $D_5(81)=4257$ y el error absoluto es $420320$.

## Cómo se verifica en Lean

**De conjuntos a diferencias.** Al ordenar las partes $a_1<\cdots<a_5$ se obtienen cinco diferencias positivas, la primera igual a $a_1$. Su suma ponderada con pesos $5,4,3,2,1$ es $n$. Cada posible colisión entre sumas se expresa como una ecuación lineal en las diferencias. El lema `target_card` prueba que evitar esas ecuaciones da el recuento deseado.

**Subdivisión.** Si todavía se desconoce el signo de alguna forma lineal, se comparan dos coordenadas. En las ramas de desigualdad estricta se resta la menor de la mayor y en la rama de igualdad se funden ambas. Lean verifica la partición, los signos y los pesos finales. La tabla `pivots` sólo propone las comparaciones. La versión original numeraba cada nodo por separado. Al dar un mismo índice a las ramas con idénticos pivotes e hijos, bastan 481 registros de 33 bits.

**Por qué basta una tabla finita.** Los pesos activos de cada rama admisible son distintos y están entre 1 y 34. Para $\Delta_h f(n)=f(n+h)-f(n)$, aplicar $\Delta_h$ elimina el parámetro de peso $h$. Por tanto, el producto de las 34 diferencias anula la sucesión en todos los índices positivos. Su orden es $1+\cdots+34=595$. Los primeros 595 valores positivos determinan el resto por el lema `unique`. El núcleo verifica tanto los recuentos iniciales como la misma recurrencia para la fórmula propuesta en `expected`. Así se obtiene `exact_sequence`.

**Una cota más ajustada.** Dos residuos con períodos diferentes pueden ser incompatibles. Por ejemplo, si $n$ es múltiplo de 4, su residuo módulo 8 sólo puede ser 0 o 4. El lema `joint_eq` agrupa todos los términos cuyo período divide a 120. Para cada uno de los 120 residuos se suman primero los coeficientes de estos términos y se toma después el valor absoluto. Los demás períodos se acotan por separado. Tras considerar el factor de escala $669278610$, `budget_ok` comprueba las cotas 1300000, 29000 y 280 para los grados 0, 1 y 2. El lema `spectral_bound` usa $x\ge0$ para reunirlas.

## Verificación independiente con Python

El [programa](verify_five.py) aplica inclusión y exclusión y reciprocidad de Ehrhart. Obtiene la cota $280x^2+29000x+1600000$, suficiente también para H1. Las tres secciones siguientes justifican este cálculo. La cuarta deduce las dos comparaciones a partir de H1.

## 1. Contar sin colisiones

Primero ordenamos las cinco partes de todas las maneras posibles. En una quíntupla positiva $u$, dos subconjuntos distintos suman lo mismo si y solo si $h\cdot u=0$ para algún vector $h$ de cinco entradas en $\{-1,0,1\}$ que contiene ambos signos. Basta cancelar los índices comunes a los dos subconjuntos. Identificar $h$ con $-h$ deja 90 hiperplanos. Evitarlos excluye también las partes repetidas, así que cada conjunto admisible aporta exactamente $5!=120$ quíntuplas.

Consideramos todas las intersecciones $F$ de estos hiperplanos que contienen algún punto estrictamente positivo, incluido el espacio entero. Escribimos $S_F$ para el conjunto de todos los hiperplanos que contienen $F$, y $C_F(n)$ para el número de puntos enteros estrictamente positivos de $F$ con suma $n$. Asignamos peso $1$ al espacio entero y, para los demás,

$$
\mu(F)=-\sum_{S_G\subsetneq S_F}\mu(G).
$$

Un punto positivo sin colisiones recibe peso total 1. Para cualquier otro, la intersección de todos los hiperplanos que lo contienen figura en el cálculo y la recurrencia hace que el peso total sea cero. Así,

$$
120D_5(n)=\sum_F \mu(F)C_F(n).
$$

En `flats`, la eliminación por filas identifica $S_F$ buscando los vectores que se reducen a cero. El programa añade una ecuación independiente por nivel. Basta llegar a rango 4, pues el rango 5 sólo admite el origen. Cada intersección con un punto positivo se obtiene por una cadena de intersecciones que contienen ese mismo punto. Si $S_G\subsetneq S_F$, entonces $F\subsetneq G$, así que descartar los espacios sin puntos positivos conserva todos los términos de la recurrencia. Permutar las coordenadas conserva los pesos y los recuentos. Por ello se extiende un representante por órbita con **todas** las ecuaciones posibles y se guardan los pesos de todos sus permutados para la siguiente suma. La contribución del representante se multiplica por el tamaño de su órbita.

## 2. Por qué bastan unos pocos valores de cada recuento

Sea $r$ el rango de las ecuaciones y $d=5-r$. Cortamos el cono $F\cap\mathbb R_{\ge0}^5$ por el plano de suma 1. Cada vértice se obtiene anulando $4-r$ coordenadas independientes de las ecuaciones iniciales. En efecto, las restricciones activas deben dejar una única dirección antes de fijar la suma. La función `rays` prueba todas esas elecciones y conserva los generadores enteros primitivos no negativos $v$. El vértice correspondiente es $v/(\sum_i v_i)$.

El corte contiene un punto estrictamente positivo si y solo si cada coordenada es positiva en algún vértice. Basta promediar los vértices para la vuelta. En ese caso el politopo tiene dimensión $d-1$ y su interior relativo coincide con el conjunto de sus puntos estrictamente positivos.

Tomamos $p$ igual al mínimo común múltiplo de 2 y las sumas de los generadores primitivos. Multiplicar el politopo por $p$ vuelve enteros todos sus vértices. Por el [teorema de Ehrhart y la reciprocidad de Ehrhart–Macdonald, teorema 0.1 y proposición 0.2 de Klazar](https://kam.mff.cuni.cz/~klazar/ehrhart.pdf#page=1), el número de puntos enteros en el interior relativo de la dilatación por $n$, precisamente $C_F(n)$, es un polinomio de grado a lo sumo $d-1$ en cada clase módulo $p$, para **todo** $n\ge1$.

Por tanto, en cada clase bastan los primeros $d$ valores positivos de $n$. La función `counts` recorre las coordenadas libres positivas con suma a lo sumo $pd$ mediante sus sumas parciales estrictamente crecientes. Las ecuaciones reducidas determinan las demás coordenadas, que deben ser enteras y positivas. Se descartan los totales superiores a $pd$. La función `interpolate` reconstruye cada polinomio en $x=n-81$ por diferencias finitas con fracciones exactas.

## 3. Acotar los coeficientes

El programa encuentra 1, 6, 38, 139 y 113 órbitas de rangos 0 a 4. Para cada una multiplica el polinomio por $48\mu(F)$ y por el tamaño de la órbita, pues $5760/120=48$. Antes de tomar extremos agrupa las contribuciones de igual período, usando el período común 24 para todos los que dividen a 24. Esto conserva cancelaciones entre términos.

Para cada potencia de $x$ y cada paridad, la suma de los mínimos de cada grupo acota el coeficiente total por abajo, y la suma de los máximos lo acota por arriba. Todos los períodos son pares. Al restar el polinomio objetivo, los coeficientes de grados 4 y 3 son cero. Para los grados 0, 1 y 2, respectivamente, los extremos calculados son

- **Par**, cotas inferiores $(-6591267/7,-201841/7,-253)$ y superiores $(10938342/7,159597/7,826/3)$.
- **Impar**, cotas inferiores $(-4888896/7,-110960/7,-58)$ y superiores $(7135304/7,96128/7,466/3)$.

Como $x\ge0$, al acotar los valores absolutos por 1600000, 29000 y 280 se obtiene la cota independiente del programa.

## 4. Pasar a los vecinos

Sea $n\ge82$ par. Con la cota más amplia de H1, restamos al límite inferior del vecino impar el límite superior de $D_5(n)$, todo multiplicado por 5760. Si $u=n-82$ e $y=n-81$, obtenemos

$$
\begin{aligned}
5760(D_5(n-1)-D_5(n))&\ge 27u^3+3559u^2+134463u+462455,\\
5760(D_5(n+1)-D_5(n))&\ge 43y^3+6346y^2+295442y+3552480.
\end{aligned}
$$

Ambas expresiones son positivas. Para los pares menores basta la tabla hasta 81. El programa la calcula por la fórmula de intersecciones, con $D_5(0)=0$ por definición, y la contrasta con una enumeración independiente. Esta última añade las partes en orden creciente. Al añadir una parte $a$, el conjunto de sumas anteriores y su traslación por $a$ deben ser disjuntos. Si se superponen ya existe una colisión y ninguna extensión la puede eliminar.

## Reproducción

Desde la raíz del repositorio, el primer comando comprueba la cota independiente y los 82 recuentos con Python 3.10 o posterior, sin paquetes externos. El segundo revisa el certificado con Lean 4.36.0 y las [dependencias fijadas](../README.md#lean).

```sh
python3 -I oeis/A275972/verify_five.py
lake env lean -j 1 --error=warning oeis/A275972.lean
```
