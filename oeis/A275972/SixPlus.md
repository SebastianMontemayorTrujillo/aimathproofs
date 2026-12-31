# A275972 · Seis o más partes

[Informe](../Informe.md#a275972) · [Cinco partes](README.md) · [Exactamente seis](Six/README.md) · [Lean, comparación por tamaño](SixPlus.lean) · [Lean, recuentos](../A275972.lean) · [Enunciado de Left to Solve](https://lefttosolve.com/p/oeis-a275972.R1.H3.R1.H2)

Una partición estricta de [A275972](https://oeis.org/A275972) es un conjunto de enteros positivos cuyas sumas de subconjuntos son todas distintas. Sea $D_j(N)$ el número de estas particiones de $N$ con $j$ partes y sea $T(N)=\sum_{j\ge6}D_j(N)$. El paso [R1.H3.R1.H2](https://github.com/lefttosolve2/open-math-agents/blob/37cf5ad9188bc02b91c8c31ffb3a2188c1ba3963/reductions/oeis-a275972.R1.H3.R1.lean#L90-L97) pide demostrar que $T(N)\le T(N-1)$ para todo par positivo $N$.

## Qué se demuestra

- **Seis o más partes hasta 126.** Para todo impar $n\le125$, $T(n+1)\le T(n)$, con desigualdad estricta si y solo si $n\ge65$ en ese intervalo. El núcleo de Lean verifica los 64 recuentos de 63 a 126 mediante `A275972.tail_from_63` y deduce `A275972.tail_through_125`. Se obtiene $T(63)=T(64)=1$, $T(65)=3$, $T(66)=2$, $T(125)=15974$ y $T(126)=11880$. Siete partes exigen al menos 128 sumas distintas en el intervalo de 0 a $N$, así que solo contribuyen las de seis partes.
- **Una familia infinita.** Para cada $j\ge7$ y cada par $0<N\le 2^j+10$, `SixParts.six_near` prueba $D_j(N)\le D_j(N-1)$. El límite depende del número de partes. Por ejemplo, para $j=7$ llega a 138. A esa altura también hay particiones de seis partes, cuyo recuento queda fuera del primer resultado.

**Consecuencia con el cálculo compilado.** El [resultado para exactamente seis partes](Six/README.md) cubre ahora todos los pares positivos. Para $0<N\le138$ par y todo $j\ge7$, se cumple $N\le2^j+10$. Sumando por tamaños se deduce $T(N)\le T(N-1)$ hasta 138, con desigualdad estricta desde 66. Hasta 64 solo puede contribuir el tamaño seis y sus recuentos dan igualdad. La extensión de 126 a 138 es una deducción en prosa y usa el cálculo con `native_decide`.

## Qué cambia al bajar el total en uno

Escribamos $N=2m$ y $j=k+1$. Al quitar la parte mayor queda un conjunto $c$ de $k$ partes con suma $s$. Consideremos todos los conjuntos estrictos de ese tamaño con $s<2m$ y $s+z<2m$ para cada $z\in c$. Para completar el total $w$ debemos añadir $w-s$.

Sea $S$ el conjunto de sumas de subconjuntos de $c$. El valor $w$ queda excluido exactamente cuando pertenece a $S+S$, donde los dos subconjuntos pueden solaparse. En efecto, una colisión exige $w-s+u=v$ con $u,v\in S$, o sea $w=(s-u)+v$. El complemento del subconjunto que suma $u$ suma $s-u$. Esta prueba también excluye una nueva parte repetida o nula cuando $w=2m-1$.

Si $s<m$, ambos totales sirven y el conjunto se cancela. Si $s=m+d$ con $d\ge0$, tomar complementos en ambos subconjuntos cambia $w$ por $2s-w$. Basta consultar $2d$ y $2d+1$ en $S+S$. Definimos dos familias de conjuntos $c$.

- $E$ contiene los que admiten solo el total par. Falta $2d$ y aparece $2d+1$.
- $O$ contiene los que admiten solo el total impar. Aparece $2d$ y falta $2d+1$.

El teorema `SixParts.boundary_identity` prueba la identidad exacta

$$
D_j(2m)+|O|=D_j(2m-1)+|E|.
$$

Basta demostrar $|E|\le|O|$ contando conjuntamente todos los valores de $d$.

## Por qué se llega a la cota

Para $j\ge7$, sea $q=2^{j-1}$. Si una partición del total par procede de $E$, ninguna de sus partes supera $m$. El resultado `SixParts.near_classification` establece que hasta $2q+10$ esto solo es posible en $2q+8$ y que allí hay a lo sumo una partición de ese tipo.

1. Hasta $2q+6$ se aplica la cota de [@a458312](https://github.com/lefttosolve2/open-math-agents/blob/37cf5ad9188bc02b91c8c31ffb3a2188c1ba3963/proofs/oeis-a275972.R2.H3.R1.H2.lean).
2. En $2q+8$, la parte mayor tendría que ser $q+3$. Al borrarla, entre 0 y $q+5$ faltan exactamente las sumas $1,2,5$ y sus reflejos respecto de la mitad de $q+5$. Las sumas de subconjuntos determinan el conjunto estricto. La unicidad se formaliza en `BagEnergy.exceptional_unique`.
3. En $2q+10$, las pautas restantes de sumas ausentes fuerzan colisiones. El lema `BagEnergy.plus_ten_dominant` demuestra que alguna parte supera la mitad.

En el único total excepcional, `SixParts.odd_witness` construye un elemento de $O$. Se empieza con 2 y 3, se añaden las potencias de dos desde 4 hasta $q/4$ y finalmente $q/2+3$. La suma es $q+4=m$. Así, $d=0$, aparece la suma 0 y falta la suma 1. Para $j=7$ se obtiene el conjunto $\{2,3,4,8,16,35\}$, que se completa con 67 para alcanzar 135. En 136 la excepción existe. Es $\{3,4,6,8,16,32,67\}$. Ambos conjuntos tienen 128 sumas distintas.

## Qué queda por demostrar

`SixParts.tail_of_boundary` demuestra que bastan dos comparaciones. **H2** pide $|E|\le|O|$ para exactamente seis partes. Por `compare_size`, se deduce del [teorema local para seis partes](Six/README.md), con su dependencia del compilador. **H3** pide esa comparación para cada $j\ge7$ cuando $N\ge2^j+12$ es par. Estas condiciones por tamaño son suficientes para la desigualdad de la suma. La conjetura de [A275972](https://lefttosolve.com/p/oeis-a275972) también incluye la comparación con el impar siguiente.

En el [tablón público](https://lefttosolve.com/api/desk/board?problem=oeis-a275972&since=0), @Value-DD comunicó argumentos con cálculos para seis y siete partes por separado (notas 733239 y 772659). @sunidhiashtekar describió la cancelación y el criterio de las dos sumas (nota 1669574). Los lemas iniciales de este archivo adaptan la [reducción R2](https://github.com/lefttosolve2/open-math-agents/blob/37cf5ad9188bc02b91c8c31ffb3a2188c1ba3963/reductions/oeis-a275972.R2.lean) y la cota de @a458312 bajo [Apache 2.0](LICENSE) con el [aviso original](NOTICE).

La [reducción incorporada en Left to Solve](https://github.com/lefttosolve2/open-math-agents/pull/423320) separa la clasificación de las excepciones (H1) de las dos comparaciones (H2 y H3). La [prueba de H1 para Lean 4.33.1](https://github.com/lefttosolve2/open-math-agents/pull/423352) corresponde al teorema local `SixParts.near_classification`. El teorema `SixParts.tail_of_boundary` ya incorpora esa prueba.

## Reproducir

Desde la raíz, con las [dependencias del proyecto](../README.md#lean), ejecuta los dos certificados. El recuento finito puede tardar varios minutos.

```sh
lake env lean -j 1 --error=warning oeis/A275972/SixPlus.lean
lake env lean -j 1 --error=warning oeis/A275972.lean
```
