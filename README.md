# Cancelación en grafos temporales hamiltonianos

La [conjetura 1 de Malay Dutta](https://arxiv.org/abs/0812.3214v2) se cumple para todos los grafos, enumeraciones y bases canónicas de orden $n$ **si y solo si $n\le 5$**. Para cada $n\ge 6$ hay un contraejemplo. El [teorema principal](HamiltonianTimeGraphs/Classification.lean) en Lean 4 es

```lean
theorem cancellation_iff (n : ℕ) : Cancellation n ↔ n ≤ 5
```

El primer contraejemplo tiene $n=6$ y falla en $m=1$ y $m=3$. Para $m=1$ se obtiene

$$
f^{(1)}(e_1)=1,\qquad
\sum_{i>1}f^{(i)}(e_1)=1,\qquad
\sum_{i\ge 1}f^{(i)}(e_1)=1+1=0.
$$

El [teorema 8](HamiltonianTimeGraphs/Cancellation.lean) sigue siendo válido. En $\mathbb F_2$ implica exactamente la identidad

$$
\sum_{i>m} f^{(i)}(e_m)=f^{(m)}(e_m).
$$

Incluso si se anulan todas las filas prohibidas de $g$, ambos lados pueden valer uno.

## Comprobar la prueba

Con [Elan](https://github.com/leanprover/elan) instalado, ejecuta estos comandos desde la raíz del repositorio. El proyecto fija Lean y Mathlib en la versión 4.37.1.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v HamiltonianTimeGraphs
```

[Audit.lean](Audit.lean) muestra los enunciados y los axiomas de los resultados centrales. Solo aparecen `propext`, `Classical.choice` y `Quot.sound`. Las comprobaciones finitas usan el núcleo de Lean. Para volver a comprobar también las dependencias en un entorno vacío se puede ejecutar `lake env leanchecker --fresh HamiltonianTimeGraphs`.

## Qué se formalizó

Se siguen las secciones 3 y 4 de [Dutta, arXiv:0812.3214v2, pp. 3–7](https://arxiv.org/pdf/0812.3214v2#page=3). En el código y en el ejemplo, vértices y tiempos empiezan en cero. Los índices de las aristas del complemento empiezan en uno.

- [`Basic.lean`](HamiltonianTimeGraphs/Basic.lean) define una arista como $(a,b,t)$. Es incidente en $p$ cuando $p(t)=a$ y $p(t+1)=b$. Los triples $(a,a,t)$ son coordenadas siempre nulas, por lo que omitirlos solo elimina bloques vacíos.
- La incidencia simple es $T(p)$. La incidencia por pares es $T_P(p)(e,e')=T(p)(e)T(p)(e')$. El espacio $H_P^n$ es el generado por todas las $T_P(p)$ y la proyección es $P(g)(e)=g(e,e)$. El soporte exige $g(e,e')=0$ para **todo** $e\notin G$ y **todo** $e'$.
- [`Filtration.lean`](HamiltonianTimeGraphs/Filtration.lean) exige que la lista enumere todo el complemento sin repeticiones. El nivel de $p$ es el primer $i$ tal que $G_i$ admite $p$.
- [`Basis.lean`](HamiltonianTimeGraphs/Basis.lean) exige independencia lineal y que cada prefijo genere $H^n(G_i)$. Los índices de la base son las propias permutaciones. Como los escalares son cero o uno, basta dar el conjunto $A$ de índices con coeficiente uno.

## Un contraejemplo que se puede revisar a mano

### El grafo y el vector

La tabla da los pares $(a,b)$ permitidos en cada tiempo. Son las 17 aristas de [`G`](HamiltonianTimeGraphs/ExampleData.lean).

| Tiempo | Pares permitidos |
|---:|---|
| 0 | $(1,2),(3,2),(4,2),(5,2)$ |
| 1 | $(2,3),(2,5)$ |
| 2 | $(3,1),(4,1),(4,3),(4,5),(5,1)$ |
| 3 | $(3,0),(5,0)$ |
| 4 | $(0,1),(0,3),(0,4),(0,5)$ |

Se añaden primero

$$
e_1=(3,5,2),\quad e_2=(1,0,4),\quad
e_3=(5,1,3),\quad e_4=(2,4,1).
$$

Las demás aristas del complemento pueden ir en cualquier orden. Una cadena como `423501` representa la permutación $(4,2,3,5,0,1)$. Sea $Y$ el conjunto de estas diez permutaciones y sea $g=\sum_{p\in Y}T_P(p)$.

```text
124305  124503  324105  324501  325104
423105  425103  523104  524103  524301
```

Solo dos aristas prohibidas aparecen en $Y$. Para cada una, la fila $g(e,\cdot)$ es la suma de los vectores $T(p)$ de la fila correspondiente en esta tabla.

| Arista prohibida | Permutaciones que la usan |
|---|---|
| $(2,4,1)$ | `124305`, `124503`, `324105`, `324501`, `524103`, `524301` |
| $(1,0,3)$ | `324105`, `325104`, `423105`, `425103`, `523104`, `524103` |

En cada fila, la arista indicada aparece seis veces y las demás aristas utilizadas aparecen dos veces cada una. Esto prueba la cancelación de **toda** la fila. Por otra parte, $P(g)$ vale uno exactamente en

$$
(3,2,0),\quad (5,2,0),\quad (0,3,4),\quad (0,5,4).
$$

### La base canónica y los coeficientes

En $G$ no hay ningún camino hamiltoniano. En $G_3$ la segunda posición tiene que ser 2, la tercera debe ser 3 o 5 y la cuarta debe ser 3 o 5. La única transición permitida entre estas dos últimas posiciones es $3\to5$. Al completar las posiciones restantes sin repetir vértices quedan exactamente `123504`, `423501` y `423510`. Los dos primeros ya aparecen en $G_1$. El tercero requiere $e_3$.

La siguiente tabla da, en orden de incorporación, siete vectores de una [base canónica](HamiltonianTimeGraphs/ExampleBasis.lean). El pivote es una arista del camino que ningún camino de las filas anteriores utiliza. Esto prueba la independencia.

| Bloque | Camino | Pivote | Coeficiente |
|---:|---|---|---:|
| 1 | `123504` | $(3,5,2)$ | 0 |
| 1 | `423501` | $(0,1,4)$ | 1 |
| 3 | `423510` | $(5,1,3)$ | 1 |
| 4 | `324510` | $(3,2,0)$ | 1 |
| 4 | `524301` | $(5,2,0)$ | 1 |
| 4 | `124503` | $(0,3,4)$ | 1 |
| 4 | `124305` | $(0,5,4)$ | 1 |

Antes del bloque 4 ya se han incluido todos los caminos disponibles. A partir de ahí se extiende el conjunto independiente, en cada etapa, con caminos admitidos por el grafo de esa etapa hasta generar su espacio. `Filtration.complete_basis` demuestra que existe una base completa con estos requisitos. Todos los coeficientes restantes son cero.

Sea $A$ el conjunto de los seis caminos de coeficiente uno. La suma de sus vectores de incidencia vale uno exactamente en las cuatro aristas de $P(g)$ indicadas arriba. Por tanto

$$
P(g)=\sum_{p\in A}T(p),\qquad
g_c=g-\sum_{p\in A}T_P(p),\qquad P(g_c)=0.
$$

La independencia garantiza que estos son los coeficientes de la expansión canónica. El [cálculo de los bloques](HamiltonianTimeGraphs/Counterexample.lean) da los dos fallos siguientes.

| $m$ | Camino activo del bloque $m$ que usa $e_m$ | Único camino activo posterior que usa $e_m$ | Suma estricta |
|---:|---|---|---:|
| 1 | `423501` | `423510` | 1 |
| 3 | `423510` | `324510` | 1 |

En particular, $v(f^{(1)})=1$. El bloque 1 no es un ciclo.

### Por qué importa la base

La condición $P(g_c)=0$ solo anula la diagonal. En el ejemplo, $g_c(e_1,e_3)=1$ cancela la contribución de `423510` a esa entrada de $g$.

La relación

$$
T(324501)=T(423501)+T(423510)+T(324510)
$$

permite elegir `324501` en lugar de `324510` en el bloque 4, conservando el mismo pivote. Con esa elección, los cuatro coeficientes activos pertenecen al bloque 4. Entonces la suma estricta sí se anula para todo $m$, con el mismo $G$, $g$ y orden del complemento. [`BasisChoice.lean`](HamiltonianTimeGraphs/BasisChoice.lean) comprueba las dos elecciones. También muestra que, en la base inicial, el último bloque activo no admite un levantamiento soportado en $G$ porque $f^{(4)}(e_3)=1$.

## Por qué el umbral es exacto

**Para $n\le5$**, fijada una arista de una permutación, se puede elegir una segunda arista del mismo camino (puede coincidir con la primera) de modo que ambas fijen todas las posiciones salvo, a lo sumo, una. La biyectividad determina la posición que falta. Si la primera arista está prohibida, esa entrada de la matriz $g$ aísla el coeficiente del camino en una expansión por incidencias de pares y lo fuerza a ser cero. Por tanto $P(g)\in H^n(G)$ y la independencia deja todos los coeficientes activos en el bloque cero. [`Small.lean`](HamiltonianTimeGraphs/Small.lean) prueba también que la condición $P(g)\in H^n(G)$ es suficiente en cualquier orden.

**Para $n\ge6$**, se antepone un vértice obligatorio 0 y se incrementan en uno los tiempos y las etiquetas originales. La nueva primera arista queda determinada por el origen de la antigua primera arista. Esto define una [transformación lineal](HamiltonianTimeGraphs/Padding.lean) de las incidencias simples y por pares que conserva el soporte y conmuta con $P$. En [`PaddingBasis.lean`](HamiltonianTimeGraphs/PaddingBasis.lean) se añaden primero las aristas trasladadas del complemento. Así se conservan los bloques originales y se puede completar la base. Cada fallo se transporta al orden siguiente.

El resultado clasifica la cancelación propuesta. Por sí solo no decide la cuestión $\mathrm P$ frente a $\mathrm{NP}$.
