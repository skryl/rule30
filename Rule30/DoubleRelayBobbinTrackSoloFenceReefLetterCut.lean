import Rule30.DoubleRelayBobbinTrackSoloFenceReefLetterRank

/-! The true queue length identifies the address of the unselected first middle high. Changing the freshly written middle cell alone changes the received word and fixed-site verdict. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Letter.Array
open Door
variable {g n i k : Nat} {p : Data}

theorem fitBound (e : i<n) (w : Fits g k) :
    k+1<steps g i ∧ steps g i<steps g (n+i) := by
  have a : 15*g≤15*(g*(i+1)) :=
    Nat.mul_le_mul_left _ (by rw [Nat.mul_succ];omega)
  have b := w.2
  have c := Nat.mul_pos (show 0<g by omega) (show 0<n by omega)
  unfold steps
  rw [Nat.add_assoc n i 1,Nat.mul_add g n (i+1)]
  omega

theorem relay (e : i<n) (v : 2≤g) (u : Leading (mark p) i) (k : Nat) :
    At (run (board g n p) (date k)) (pin g n i k) (mark p i) := by
  rw [date,run_add]
  exact (openSlot e v u).relay k

def setPin (g n i k : Nat) (p : Data) (b : Bool) :=
  overwrite (run (board g n p) (date k)) (pin g n i k) b
def remaining (g n i k : Nat) := 6*(steps g (n+i)-k)

theorem replace (g n i k : Nat) (p : Data) (b : Bool) {s : Int}
    (a : s≠pin g n i k+2) :
    setPin g n i k p b s=run (board g n p) (date k) s := if_neg a

/-- Every exposed rung, including the independently produced letter
and the sending station, is a one-site control. At most its duration
through the physical endpoint is claimed on a changed run. -/
theorem edit (e : i<n) (v : 2≤g) (u : Leading (mark p) i)
    (l : k≤steps g (n+i)) (b : Bool) :
    let z := setPin g n i k p b
    let t := remaining g n i k
    date k+t=timer g (n+i) ∧ z (pin g n i k+2)=b ∧ run z t 2=b ∧
    (∀j<t,¬flash z 0 j) ∧ (flash z 0 t ↔ b=true) ∧
    (∀j<t+1,¬bell z j) ∧ (bell z (t+1) ↔ b=true) := by
  let z := setPin g n i k p b
  have a : At z (pin g n i k) b := (relay e v u k).edit b
  have m := a.live
  rw [show pin g n i k=3*↑(steps g (n+i)-k) by
    unfold pin;have := arrival g n i;omega] at a
  have r : 3*↑(steps g (n+i)-k)=(0:Int)+3*↑(steps g (n+i)-k) := by omega
  have f := (a.endPoint r).live
  rw [Int.zero_add] at f
  exact ⟨by rw [timer_eq];unfold date remaining;omega,m,f,fun _ l => a.early r l,
    a.listen r,a.gap⟩

theorem replaceWrite (e : i<n) (v : 2≤g) (u : Leading (mark p) i)
    (w : Fits g k) (b : Bool) :
    let z := setPin g n i (k+1) p b
    let t := remaining g n i (k+1)
    receive z 0 t=reply b ∧ (flash z 0 t ↔ b=true) ∧ (bell z (t+1) ↔ b=true) := by
  have a := fitBound e w
  have h := edit e v u (k:=k+1) (by omega) b
  refine ⟨?_,h.2.2.2.2.1,h.2.2.2.2.2.2⟩
  exact (signal ((relay e v u (k+1)).edit b) (y:=0)
    (k:=steps g (n+i)-(k+1)) (by unfold pin;have := arrival g n i;omega) (by omega)).2

/-- The appendant produced in the local execution cone, the raw
sender, and the later consumed word are all contacts of one row. -/
theorem routed (e : i<n) (v : 2≤g) (u : Leading (mark p) i)
    (m : mark p i=true) (w : Fits g k) :
    let y := board g n p
    let t := source n (mark p)
    let q := receive y (pin g n i (k+1)) (date (k+1))
    sender y (pin g n i k) (date k)=partAt t i ∧
    (tape t (3*i+2)).head?=some (run y (timer g i) (station g n+2)) ∧
    post (3*i+2) true=q ∧ 3*i+2+(tape t (3*i+2)).length+1=3*(n+i)+1 ∧
    q=receive y 0 (timer g (n+i)) ∧
    (tape t (3*(n+i)+1)).head?=some (run y (timer g (n+i)) 2) := by
  obtain ⟨a,b,c,d⟩ := address e u m
  obtain ⟨s,t,_⟩ := first e v u m
  obtain ⟨_,l,r⟩ := localPins p e v w
  have z := (reads e v u).2
  rw [generated e u,m] at z
  have f := t.1.1
  rw [Int.zero_add] at f
  dsimp only
  rw [l,r,z,read _ e,m,s.1.1,f]
  exact ⟨rfl,a,b,c,rfl,d⟩

end Letter.Array

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
