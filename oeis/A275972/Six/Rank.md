# A275972 · Seis partes y totales pares desde 666

Sea $D_6(n)$ el número de conjuntos de seis enteros positivos que suman $n$ y cuyas 64 sumas de subconjuntos son distintas. Para todo **par $n\ge666$**, la demostración con cálculo exacto de esta página da

$$
D_6(n-1)>D_6(n)<D_6(n+1).
$$

Reconstruimos el argumento de [@Value-DD, nota 733239](https://lefttosolve.com/api/desk/board?problem=oeis-a275972&since=0). El intervalo inferior a 666 requiere un cálculo aparte.

## Contar las colisiones

Las $T(n)=\binom{n-1}{5}$ composiciones positivas de $n$ en seis posiciones son tuplas $x$. Dos subconjuntos distintos suman lo mismo si y solo si $a\cdot x=0$ para algún vector $a\in\{-1,0,1\}^6$ con ambos signos. Al identificar $a$ con $-a$ quedan $(3^6-2\cdot2^6+1)/2=301$ normales. Una tupla sin colisiones tiene sus entradas distintas y cada conjunto admisible aparece en $6!=720$ órdenes.

Fijamos un orden de las normales. Una normal es **activa** si se anula en $x$. Contamos incidencias sobre todas las tuplas de suma $n$.

- $S_1$ cuenta las normales activas.
- $S_2$ cuenta las parejas activas $a<b$ en las que $a$ es la primera normal del plano generado por ambas.
- $S_3$ cuenta las ternas activas independientes $a<b<c$ en las que $a$ es la primera normal del espacio generado por las tres y la pareja $b,c$ cumple la regla de $S_2$.

Si hay $r>0$ normales activas, la primera de ellas, $a_0$, forma $r-1$ parejas contadas. Cada pareja restante $b,c$ genera una terna contada $a_0,b,c$, pues si $a_0$ perteneciera al plano de $b,c$, la pareja no cumpliría la regla. Por tanto, para esa tupla, uno menos el número de normales activas más el de parejas contadas queda entre cero y el número de ternas contadas. Si $r=0$, ese valor es uno. Sumando, con $P=T-S_1+S_2$, obtenemos

$$
0\le P(n)-720D_6(n)\le S_3(n).
$$

## Cálculo exacto de $P$

Para una matriz $A$ de $r$ normales independientes estudiamos el politopo $x\ge0$, $Ax=0$, $\sum x_i=1$. Solo interesan los casos con algún punto estrictamente positivo. Entonces el politopo tiene dimensión $5-r$ y su interior relativo exige precisamente $x_i>0$.

Para encontrar sus vértices tomamos $r+1$ columnas de $A$ y calculamos el vector de cofactores con signos alternos. Si es no nulo y tiene un solo signo, lo orientamos en positivo, completamos con ceros y normalizamos para que sume uno. Esto recorre todos los vértices. En efecto, en el soporte de un vértice el núcleo tiene dimensión uno, pues de otro modo se podría perturbar el punto en ambos sentidos conservando la suma. Basta ampliar una base de columnas de ese soporte a una base de rango $r$ y añadir la columna dependiente. Hay un punto estrictamente positivo si y solo si los soportes de los vértices cubren las seis posiciones, como se ve tomando su promedio.

Con una normal, los denominadores de los vértices dividen a 2. Con dos, `rank.cpp` verifica que dividen a 12 tras dividir los cofactores por su máximo común divisor. Por el [teorema de Ehrhart](https://www.maths.ed.ac.uk/~v1ranick/papers/beckrobins2.pdf#page=91) y la [reciprocidad de Ehrhart y Macdonald](https://www.maths.ed.ac.uk/~v1ranick/papers/beckrobins2.pdf#page=103) en el libro de Beck y Robins, teoremas 3.23 y 4.1, para $n>0$ basta interpolar $S_1$ por paridad hasta grado 4 y $S_2$ por residuo módulo 12 hasta grado 3.

El programa genera `samples.csv` para $1\le n\le72$ recorriendo tuplas ordenadas y multiplicando por su número de permutaciones distintas. Esta simetría vale también para $S_2$. Un plano activo con $q$ normales aporta exactamente $q-1$ parejas, independientemente del orden elegido.

## Cota de las ternas

Para cada terna contada, sea $B$ la matriz que antepone a $A$ una fila de unos. Sean $D$ el máximo valor absoluto de sus menores de orden 4, $g$ su máximo común divisor y $g_3$ el máximo común divisor de los menores de orden 3 de $A$. Definimos

$$
h=D/g,\qquad o=g/\gcd(g,g_3).
$$

La red $L$ generada por las columnas de $B$ tiene índice $g$ en $\mathbb Z^4$ por la forma normal de Smith. Al añadir $e_1$ como columna, el índice pasa a $\gcd(g,g_3)$. Así $o$ es el orden de $e_1$ módulo $L$. Para que $Bx=me_1$ tenga solución entera hace falta $o\mid m$.

Elegimos cuatro columnas de determinante absoluto $D$. Su red $L_0$ tiene índice $h$ en $L$. Los dos coeficientes libres $u,v$ deben dar una clase fija en $L/L_0$. Como las dos columnas restantes generan ese cociente y $D\mathbb Z^4\subseteq L_0$, en cada bloque de $D\times D$ valores consecutivos de $u,v$ hay exactamente $D^2/h$ parejas compatibles. Cada pareja determina los otros cuatro coeficientes de forma única.

Para $m\ge6$ se necesitan $u,v\ge1$ y $u+v\le m-4$. Los bloques que empiezan en $(1+iD,1+jD)$ solo pueden contribuir si $i+j\le\lfloor(m-6)/D\rfloor$. Hay a lo sumo $\binom{\lfloor(m-6)/D\rfloor+2}{2}$ bloques. Multiplicando por $D^2/h$, la contribución de cada terna queda acotada por

$$
\frac{(m-6+D)(m-6+2D)}{2h}.
$$

El programa distingue espacios de filas por sus menores máximos normalizados por signo y máximo común divisor. Es una identificación exacta. Un cambio de base multiplica los menores por el mismo factor y, en sentido inverso, al elegir un menor no nulo, la regla de Cramer recupera las coordenadas de las otras columnas mediante cocientes de menores. Al recorrer las parejas y ternas en orden lexicográfico, se registra para cada espacio el menor índice de una normal que lo genera junto con otras. Toda normal de ese espacio puede completarse a una base con las normales de la pareja o terna inicial.

El programa encuentra 35 700 parejas factibles en 26 900 planos y 2 076 360 ternas independientes factibles en 795 495 espacios. De ellas, 1 301 290 cumplen la regla de $S_3$. Cada fila de `histogram.csv` recoge $D,g,h,o$ y la cantidad de ternas contadas con esos valores.

## Doce polinomios

Para $m=n+\delta$ con $\delta=\pm1$, sumamos las cotas de las ternas usando el histograma. Descartamos los órdenes pares y el orden 3 cuando $3\nmid m$. Conservar siempre los órdenes 5 y 7 da una cota superior $U(m)$ que es cuadrática en cada clase impar módulo 12. Por tanto

$$
720\bigl(D_6(m)-D_6(n)\bigr)\ge P(m)-P(n)-U(m).
$$

Tomamos $n=n_0+12j$ con $n_0\in\{666,668,670,672,674,676\}$ y $j\ge0$. El término de grado 5 se cancela en la diferencia. Para cada una de las doce combinaciones de $n_0,\delta$, `newton.py` expresa el lado derecho multiplicado por 5040, múltiplo común de los $2h$ utilizados, como $\sum_{i=0}^4 d_i\binom ji$. Las diferencias sucesivas dan los coeficientes de `lower.csv`. En cada fila $d_0>0$ y todos los demás coeficientes son no negativos, lo que prueba la desigualdad estricta para toda la clase.

El mismo cálculo produce `bounds.csv` para comparar la hipótesis de Lean con el argumento externo. Cada fila contiene, por orden decreciente de grado, los coeficientes de $p(n)=60480 P(n)$ para una clase módulo 12. Las filas impares incluyen también los de $e(n)=60480 U(n)$. El factor $60480=12\cdot5040$ permite escribir ambos polinomios con coeficientes enteros. Por tanto, las cotas que deben justificarse para $n\ge665$ son

$$
43545600 D_6(n)\le p(n),\qquad
p(n)\le43545600 D_6(n)+e(n)\quad\text{si }n\text{ es impar}.
$$

## Reproducción

Copia [rank.cpp](rank.cpp) y [newton.py](newton.py) en un directorio de trabajo vacío y ejecuta allí los comandos con C++17 y Python 3.10 o posterior. Mantén activadas las comprobaciones `assert` en ambos lenguajes.

```sh
clang++ -O3 -std=c++17 rank.cpp -o rank
./rank
python3 -I newton.py > lower.csv
```
