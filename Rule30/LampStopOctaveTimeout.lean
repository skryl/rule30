import Rule30.LampStopOctaveTimeoutCheck

/-!
A destructive zero test, with an onward pulse. The nominal date T is
fixed by the installation. The arriving clock may continue for any
extra number of 34-tick periods, or forever. The emitted phase is a
bit in the ordinary phase protocol. A fresh western program can use it.
No unknown delay is copied into the installation.
-/
namespace Rule30.LampStop.Octave.Timeout
open Grid.Revisit.PhaseCounter
open HiddenFollow.Phase
open HiddenTile (Strip)
open HiddenTile.Restart (under Past)
open HiddenTile.Fir (view)
open Bridge (Arrival)
open Packet (Has evolve)
open Ruler (frame)
open Plan.Packed (join)

set_option exponentiation.threshold 1600
set_option maxRecDepth 8000

def install (late : Bool) (j : Int) (y : Row) : Row := fun i =>
  if i<j-1194 then y i else (cells late).testBit (i-(j-1194)).toNat

def prepare (late : Bool) (j : Int) (p T : Nat) (y : Row) :=
  under (Dock.tone p) (j+↑T) T (install late (j+↑T) y)

def plate := install false
def west := prepare false

variable {x y : Row} {j : Int} {a b : Bool} {p k t T n q c : Nat} {s u : State}

theorem background {i : Int} (h : Past y i) (l : i≤j+↑T-1194) (b : Bool) (p : Nat) :
    Past (prepare b j p T y) (i-4*↑T) := by
  have g : Past (install b (j+↑T) y) i := by
    intro r e
    rw [install,if_pos (by omega),h r e]
  exact g.underneath (by omega) _ _

theorem expose (h : ∀i,i<j → x i=install b j y i) :
    Strip x (j-1194) 1194 (cells b) := by
  intro r l
  rw [h _ (by omega),install,if_neg (by omega),show (j-1194+↑r-(j-1194)).toNat=r by omega]

private theorem track (v : Has (view x j) 0 n q)
    (e : test s t p n q c=true) :
    s.On (frame x t) j ∧ ∀i,i<t → Border (frame x i) j (p+i) := by
  rw [test,Bool.and_eq_true] at e
  obtain ⟨g,w⟩ := (TagRelay.Sixteen.Ending.begin v).advance e.2
  rw [Tap.plane] at g
  constructor
  · intro r l
    have y := g r l
    rw [Int.zero_add] at y
    exact y.symm
  intro i l
  refine ⟨evolve q i,?_,cleared e.1 l⟩
  intro r d
  have y := w i l r d
  rw [Tap.plane] at y
  exact y

private theorem go (w : ∀i,i<n → Border (frame x i) j (31+i))
    (v : Has (view (frame x n) j) 0 k q)
    (e : test s t (31+n) k q c=true) (r : (31+(n+t))%34=s.phase%34) :
    Arrival x j 31 s (n+t) := by
  obtain ⟨g,z⟩ := track v e
  rw [←Ruler.add] at g
  refine ⟨?_,g,r⟩
  intro i l
  by_cases a : i<n
  · exact w i a
  have m := z (i-n) (by omega)
  rwa [←Ruler.add, show n+(i-n)=i by omega,show 31+n+(i-n)=31+i by omega] at m

private theorem pending (h : Strip x (j-1194) 1194 (cells b))
    (v : ∀i,i<n → Border (frame x i) j (18+i))
    (d : Wheel.steady .third (cells b) n=true) :
    Has (view (frame x n) (j-1194)) 0 1194 (wait b n) ∧
    ∀i,i<n → Border (frame x i) (j-1194) (31+i) := by
  obtain ⟨g,z⟩ := Wheel.layers d v h
  refine ⟨?_,z⟩
  intro r l
  rw [view,Int.zero_add]
  exact (g r l).symm

private theorem launch (h : Strip x (j-1194) 1194 (cells b))
    (v : Arrival x j 18 u n) (d : Wheel.steady .third (cells b) n=true)
    (e : test s t (31+n) (1194+u.width) (join 1 1194 (wait b n) u.code) c=true)
    (r : (31+(n+t))%34=s.phase%34) : Arrival x (j-1194) 31 s (n+t) := by
  obtain ⟨g,w⟩ := pending h v.1 d
  have z : Has (view (frame x n) (j-1194)) (0+↑(1194:Nat)) u.width u.code := by
    intro i l
    rw [view,show j-1194+(0+↑(1194:Nat)+↑i)=j+↑i by omega]
    exact (v.2.1 i l).symm
  exact go w (g.append z) e r

theorem late (h : Strip x (j-1194) 1194 (cells b))
    (v : ∀i,i<34 → Border (frame x i) j (18+i)) :
    Arrival x (j-1194) 31 (if b then .low else .high) (if b then 871 else 883) := by
  obtain ⟨g,w⟩ := pending h v (steady b)
  cases b
  · exact go w g result_false_34 (by decide)
  · exact go w g result_true_34 (by decide)

theorem low (h : Strip x (j-1194) 1194 (cells b)) (v : Arrival x j 18 .low 0) :
    Arrival x (j-1194) 31 (if b then .high else .low) (if b then 883 else 871) := by
  cases b
  · exact launch h v rfl result_false_0 (by decide)
  · exact launch h v rfl result_true_0 (by decide)

theorem high (h : Strip x (j-1194) 1194 (cells b)) (v : Arrival x j 18 .high 12) :
    Arrival x (j-1194) 31 .high 883 := by
  cases b
  · exact launch h v (steady₁₂ false) result_false_12 (by decide)
  · exact launch h v (steady₁₂ true) result_true_12 (by decide)

theorem receive (h : ∀i,i<j → x i=plate j y i) (a : Arrival x j 18 .low (34*k)) :
    Arrival x (j-1194) 31 (if k=0 then .low else .high) (if k=0 then 871 else 883) := by
  by_cases e : k=0
  · subst k
    exact low (expose h) a
  rw [if_neg e,if_neg e]
  exact late (expose h) (fun i l => a.1 i (by omega))

theorem ready (h : ∀i,i<j → x i=prepare b j p T y i)
    (v : ∀i,i<T → Border (frame x i) j (p+i)) :
    (∀i,i<j+↑T → run x T i=install b (j+↑T) y i) ∧
    ∀i,i<j+↑T-1194 → run x T i=y i := by
  have g := Dock.restore (p:=p) (j:=j+↑T) (d:=T) (y:=install b (j+↑T) y) (x:=x)
    (by rw [Int.add_sub_cancel];exact h)
    (by rw [Int.add_sub_cancel];exact v)
  refine ⟨g,?_⟩
  intro i l
  rw [g _ (by omega),install,if_pos l]

theorem convert (h : ∀i,i<j → x i=west j p T y i) (a : Arrival x j p .low (T+34*k)) :
    Arrival (run x T) (j+↑T-1194) 31
      (if k=0 then .low else .high) (if k=0 then 871 else 883) ∧
    ∀i,i<j+↑T-1194 → run x T i=y i := by
  have g := ready h (fun i l => a.1 i (by omega))
  have e : (p+T)%34=18%34 := by
    have u := a.2.2
    rw [State.phase] at u
    omega
  exact ⟨receive g.1 (Wheel.move a e),g.2⟩

end Rule30.LampStop.Octave.Timeout
