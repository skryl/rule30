import Rule30.LampStopOctaveAlarm
import Rule30.HiddenTileBirchFeed

/-!
An infinite sequence of three-bit register operations. In ray coordinates
each four-plate step consumes 4776 cells. Its western inverse depends
only on cells farther east, giving a consistent initial half-row.
-/
namespace Rule30.LampStop.Octave.Stock
open HiddenTile.Birch (sameRewind)
open HiddenTile.Restart (under)

abbrev Feed := Nat → Op

def build (f : Feed) (n : Nat) (j : Int) : Nat → Row
  | 0 => fun _ => false
  | k+1 => block (f n) j (build f (n+1) (j-1224) k)

def stock (f : Feed) (n : Nat) (j : Int) : Row := fun i =>
  if i<j then build f n j ((j-i).toNat/4776+1) i else false

def start (f : Feed) (s : Fin 8) : Row := launch (stock f 0 0) 0 s

def state (f : Feed) (n : Nat) (s : Fin 8) : Nat → Fin 8
  | 0 => s
  | k+1 => (f (n+k)).apply (state f n s k)

def At (x : Row) (f : Feed) (n : Nat) (j : Int) (s : Fin 8) :=
  Edge x j .a s ∧ ∀i,i<j → x i=stock f n j i

variable {x y : Row} {i j c : Int} {f g : Feed} {n m : Nat} {s : Fin 8}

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

theorem translated (a : Part) (j c : Int) : a.port (j+c)=a.port j+c := by
  unfold Part.port
  omega

theorem sameBlock (op : Op) (h : ∀k,i+3552≤k → k<j-1224 → x k=y (k+c)) :
    block op j x i=block op (j+c) y (i+c) := by
  rw [block,block,translated,translated,translated]
  apply samePart
  intro k a _
  apply samePart
  intro l b _
  apply samePart
  intro r d _
  apply samePart
  intro m u v
  rw [op.ports] at v
  have := op.fits.2.2.2.2.2
  exact h _ (by omega) v

theorem stable (e : ∀k,f (n+k)=g (m+k)) (r q : Nat) (l : i<j)
    (b : j-i≤4776*↑r) (d : j-i≤4776*↑q) :
    build f n j r i=build g m (j+c) q (i+c) := by
  induction r generalizing n m j q i with
  | zero => omega
  | succ r ih =>
    cases q with
    | zero => omega
    | succ q =>
      rw [build,build,show f n=g m from e 0,show j+c-1224=j-1224+c by omega]
      apply sameBlock
      intro k a u
      apply ih _ _ u (by omega) (by omega)
      intro t
      rw [Nat.add_assoc,Nat.add_assoc]
      exact e _

theorem arranged (f : Feed) (n : Nat) (j : Int) (i : Int) (h : i<j) :
    stock f n j i=block (f n) j (stock f (n+1) (j-1224)) i := by
  rw [stock,if_pos h,build]
  have a : block (f n) j (build f (n+1) (j-1224) ((j-i).toNat/4776)) i=
      block (f n) (j+0) (stock f (n+1) (j-1224)) (i+0) := by
    apply sameBlock
    intro k u v
    rw [Int.add_zero,stock,if_pos v]
    have m := stable (f:=f) (g:=f) (n:=n+1) (m:=n+1) (c:=0) (fun _ => rfl)
      ((j-i).toNat/4776) ((j-1224-k).toNat/4776+1) v (by omega) (by omega)
    simpa only [Int.add_zero] using m
  simpa only [Int.add_zero] using a

theorem sameStock (e : ∀k,f (n+k)=g (m+k)) (l : i<j) :
    stock f n j i=stock g m (j+c) (i+c) := by
  rw [stock,stock,if_pos l,if_pos (by omega)]
  exact stable e _ _ l (by omega) (by omega)

theorem At.next (h : At x f n j s) :
    At (run x 3552) f (n+1) (j-1224) ((f n).apply s) :=
  step h.1 (fun r l => (h.2 r l).trans (arranged f n j r l))

theorem At.after (h : At x f n j s) (k : Nat) :
    At (run x (3552*k)) f (n+k) (j-1224*↑k) (state f n s k) := by
  induction k with
  | zero => simpa [run,state]
  | succ k ih =>
    rw [show 3552*(k+1)=3552*k+3552 by omega,run_add,
      show j-1224*↑(k+1:Nat)=j-1224*↑k-1224 by omega,state]
    exact ih.next

theorem returns (f : Feed) (s : Fin 8) (k : Nat) :
    At (run (start f s) (3552*k)) f k (-(1224*↑k)) (state f 0 s k) := by
  have h : At (start f s) f 0 0 s := starts _ _ _
  simpa only [Nat.zero_add,Int.zero_sub] using h.after k

end Rule30.LampStop.Octave.Stock
