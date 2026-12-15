import Rule30.CompassBellCrestTempoFieldCarryCantoBreak

/-! A bounded lookback keeps recognizing each launch through the setting change. Every complete phase word that occurs has the correct phase. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Fir (view)
open Alto (beat origin)


def sync (r : Nat → Row) (t p : Nat) :=
  ∃u,u≤t ∧ t≤u+Alto.window+4 ∧ ∃q,q<14 ∧ Alto.armed r u q ∧ p=(q+t-u)%14
def Timed (r : Nat → Row) (n : Nat) :=
  ∀t p,sync r t p ↔ origin n≤t ∧ p=clock n t

variable {r y : Nat → Row} {n t u k p d : Nat} {s : Bool}

theorem sufficient
    (a : ∀t p,p<14 → Alto.armed r t p → origin n≤t ∧ p=clock n t)
    (b : ∀t,origin n≤t → ∃u,u≤t ∧ t≤u+Alto.window+4 ∧ Alto.armed r u (clock n u)) :
    Timed r n := by
  intro t p
  constructor
  · rintro ⟨u,l,_,q,g,f,rfl⟩
    obtain ⟨e,z⟩ := a _ _ g f
    exact ⟨by omega,by rw [z];unfold origin at e;unfold clock Alto.phase;omega⟩
  rintro ⟨l,z⟩
  obtain ⟨u,j,v,g⟩ := b t l
  have e := (a _ _ (by unfold clock Alto.phase;omega) g).1
  refine ⟨u,j,v,clock n u,by unfold clock Alto.phase;omega,g,?_⟩
  rw [z];unfold origin at e;unfold clock Alto.phase;omega

theorem normal (h : Alto.Covered r n s) : Timed r n := by
  apply sufficient (fun _ _ l => (h.armed l).mp)
  exact fun t l => ⟨t,by omega,by omega,(h.armed (by unfold clock Alto.phase;omega)).mpr ⟨l,rfl⟩⟩

theorem adapt (h : Alto.Covered r n true) (k : Nat) (e : Bool)
    (l : t≤day n k) (g : p<14) :
    Alto.armed (cut r (day n k) e) t p ↔ origin n≤t ∧ p=clock n t := by
  rw [←show Alto.armed r t p ↔ origin n≤t ∧ p=clock n t from h.armed g]
  have a : 1≤lag e := by cases e <;> decide
  apply exists_congr
  intro b
  unfold Alto.lock
  apply and_congr_right
  intro q
  apply forall_congr'
  intro i
  apply forall_congr'
  intro u
  rw [same h k e (by omega)]

theorem alignPhase (g : origin n≤t) (l : p<14) (b : Alto.armed y t p)
    (d : Nat) (c : d+13≤Alto.window) (s : Bool)
    (sample : ∀i,i<14 → Ping.atSite y (t-Alto.window+(d+i))=
        beat s (clock n (t-Alto.window+(d+i)))) : p=clock n t := by
  obtain ⟨a,_,v⟩ := b
  let q := ((p+9)%14+d)%14
  let z := clock n (t-Alto.window+d)
  have f : ∀i : Fin 14, beat a ((q+i.val)%14)=beat s ((z+i.val)%14) := by
    intro i
    rw [show (q+i.val)%14=((p+9)%14+(d+i.val))%14 by unfold q;omega,
      ←v _ (by omega),sample _ i.isLt]
    apply congrArg (beat s)
    unfold origin at g
    unfold z clock Alto.phase
    omega
  have m : q=z := (Alto.distinct a s ⟨q,by unfold q;omega⟩
    ⟨z,by unfold z clock Alto.phase;omega⟩ f).2
  unfold q z clock Alto.phase Alto.window period at m
  unfold origin Alto.window period at g
  unfold clock Alto.phase
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
