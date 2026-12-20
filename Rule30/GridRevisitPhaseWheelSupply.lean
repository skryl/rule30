import Rule30.GridRevisitPhaseWheelProgram
import Rule30.HiddenTileBirchFeed

/-!
An infinite sequence of two-bit register operations. In ray coordinates
each three-plate step consumes 3582 cells. Its western inverse depends
only on cells farther east, giving a consistent initial half-row.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel
open HiddenTile.Birch (sameRewind)
open HiddenTile.Restart (under)

abbrev Feed := Nat → Op

def build (f : Feed) (n : Nat) (j : Int) : Nat → Row
  | 0 => fun _ => false
  | k+1 => block (f n) j (build f (n+1) (j-935) k)

def stock (f : Feed) (n : Nat) (j : Int) : Row := fun i =>
  if i<j then build f n j ((j-i).toNat/3582+1) i else false

def start (f : Feed) (s : Fin 4) : Row := launch (stock f 0 0) 0 s

def state (f : Feed) (n : Nat) (s : Fin 4) : Nat → Fin 4
  | 0 => s
  | k+1 => (f (n+k)).apply (state f n s k)

def At (x : Row) (f : Feed) (n : Nat) (j : Int) (s : Fin 4) :=
  Edge x j .a s ∧ ∀i,i<j → x i=stock f n j i

variable {x y : Row} {i j c : Int} {f g : Feed} {n m : Nat} {s : Fin 4}

theorem samePart (a : Part) (h : ∀k,i+↑a.cost≤k → k<a.port j → x k=y (k+c)) :
    placePart a j x i=placePart a (j+c) y (i+c) := by
  rw [placePart,placePart,load,load]
  split
  · rename_i l
    rw [if_pos (by omega),under,under,Part.port,Part.port,
      show (j+c-1194+↑a.cost-↑a.cost-(i+c)-1).toNat=(j-1194+↑a.cost-↑a.cost-i-1).toNat by omega]
    apply sameRewind
    intro k u
    rw [show j+c-1194+↑a.cost-↑k-1=j-1194+↑a.cost-↑k-1+c by omega]
    exact h _ (by omega) (by unfold Part.port;omega)
  rw [if_neg (by omega),show i+c-(j+c-1194)=i-(j-1194) by omega]

theorem sameBlock (op : Op) (h : ∀k,i+2647≤k → k<j-935 → x k=y (k+c)) :
    block op j x i=block op (j+c) y (i+c) := by
  rw [block,block,show j+c-315=j-315+c by omega,show j+c-624=j-624+c by omega]
  apply samePart
  intro k a _
  apply samePart
  intro l b _
  rw [op.cost] at b
  apply samePart
  intro r d e
  simp only [Part.port,Part.cost] at a d e
  exact h _ (by omega) (by omega)

theorem stable (e : ∀k,f (n+k)=g (m+k)) (r q : Nat) (l : i<j)
    (b : j-i≤3582*↑r) (d : j-i≤3582*↑q) :
    build f n j r i=build g m (j+c) q (i+c) := by
  induction r generalizing n m j q i with
  | zero => omega
  | succ r ih =>
    cases q with
    | zero => omega
    | succ q =>
      rw [build,build,show f n=g m from e 0,show j+c-935=j-935+c by omega]
      apply sameBlock
      intro k a u
      apply ih _ _ u (by omega) (by omega)
      intro t
      rw [Nat.add_assoc,Nat.add_assoc]
      exact e _

theorem arranged (f : Feed) (n : Nat) (j : Int) (i : Int) (h : i<j) :
    stock f n j i=block (f n) j (stock f (n+1) (j-935)) i := by
  rw [stock,if_pos h,build]
  have a : block (f n) j (build f (n+1) (j-935) ((j-i).toNat/3582)) i=
      block (f n) (j+0) (stock f (n+1) (j-935)) (i+0) := by
    apply sameBlock
    intro k u v
    rw [Int.add_zero,stock,if_pos v]
    have m := stable (f:=f) (g:=f) (n:=n+1) (m:=n+1) (c:=0) (fun _ => rfl)
      ((j-i).toNat/3582) ((j-935-k).toNat/3582+1) v (by omega) (by omega)
    simpa only [Int.add_zero] using m
  simpa only [Int.add_zero] using a

theorem sameStock (e : ∀k,f (n+k)=g (m+k)) (l : i<j) :
    stock f n j i=stock g m (j+c) (i+c) := by
  rw [stock,stock,if_pos l,if_pos (by omega)]
  exact stable e _ _ l (by omega) (by omega)

theorem At.next (h : At x f n j s) :
    At (run x 2647) f (n+1) (j-935) ((f n).apply s) :=
  step h.1 (fun r l => (h.2 r l).trans (arranged f n j r l))

theorem At.after (h : At x f n j s) (k : Nat) :
    At (run x (2647*k)) f (n+k) (j-935*↑k) (state f n s k) := by
  induction k with
  | zero => simpa [run,state]
  | succ k ih =>
    rw [show 2647*(k+1)=2647*k+2647 by omega,run_add,
      show j-935*↑(k+1:Nat)=j-935*↑k-935 by omega,state]
    exact ih.next

theorem returns (f : Feed) (s : Fin 4) (k : Nat) :
    At (run (start f s) (2647*k)) f k (-(935*↑k)) (state f 0 s k) := by
  have h : At (start f s) f 0 0 s := starts _ _ _
  simpa only [Nat.zero_add,Int.zero_sub] using h.after k

end Rule30.Grid.Revisit.PhaseCounter.Wheel
