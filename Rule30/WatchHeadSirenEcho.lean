import Rule30.WatchHeadSirenRoute

/-! A scheduled clearance replays the whole calibrated upper half-row. The same signal train occurs even when the tape is empty from the start. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower
open Pulse (Word)
open CTS (Program)
open Ruler (frame)
open Watched.Control (ground field clock push column backward periodic)

open Plan (Target)
open Siren (target)
variable {p : Target} {w : Word} (m : Board p w)

theorem repeatUpper {k t : Nat} (e : m.deck.E+t=2^k*156)
    (i : Int) (h : m.deck.tap k≤i) :
    m.deck.row t i=datum m.deck i := by
  have u : m.panelOf.tap (k+1)<i := by
    rw [Mount.panelOf,sameTap]
    exact Int.lt_of_lt_of_le (m.deck.decrease k) h
  have b := m.panelOf.periodic 0 (k+1) 78 i u
  rw [Nat.zero_add,Nat.pow_succ,Nat.mul_assoc,show 2*78=156 by rfl,
    ←e,Splice.zero] at b
  rw [←aligned m.deck]
  exact b

theorem repeatFuture {k t : Nat} (e : m.deck.E+t=2^k*156)
    (n : Nat) (i : Int) (h : m.deck.tap k≤i) :
    run m.x (Mount.time (p:=(target p).prog) t+n)
        (m.d+i+↑(Mount.time (p:=(target p).prog) t+n:Nat)) =
      frame (datum m.deck) n i := by
  rw [←m.running,Ruler.add]
  change frame (m.deck.row t) n i=_
  apply Ruler.same _ n i (Int.le_refl _)
  exact fun j a => repeatUpper m e _ (Int.le_trans h a)

theorem scheduled (d : Nat) (h : w.length≤d) :
    let k := 12*d+4
    ∃ s, m.deck.E+s=2^k*155 ∧
      m.sensor k s=true ∧ m.Next s k (2^k) ∧
      m.deck.E+(s+2^k)=2496*4096^d ∧
      m.sensor k (s+2^k)=false := by
  let k := 12*d+4
  have a : m.deck.E≤2^k := by
    apply Nat.le_trans (range 0 (Siren.encode w)).2
    apply Nat.pow_le_pow_right (by decide)
    unfold k limit
    rw [Siren.size]
    omega
  let s := 2^k*155-m.deck.E
  have f : m.deck.E+s=2^k*155 := by unfold s;omega
  have e : m.deck.E+(s+2^k)=2^k*156 := by omega
  have l : m.panelOf.E+(m.deck.E+s)=2^k*155 := by
    rw [show m.panelOf.E=0 from rfl,Nat.zero_add,f]
  refine ⟨s,f,?_,?_,?_,unqualified m e⟩
  · rw [Mount.sensor,←aligned m.deck]
    exact m.panelOf.active _ _ _ l
  · rw [Mount.Next,←aligned m.deck]
    exact m.panelOf.firstClear (by rw [l];exact Nat.dvd_mul_right ..)
  rw [e]
  unfold k
  rw [Nat.pow_add,Nat.pow_mul]
  change 4096^d*16*156=2496*4096^d
  omega

theorem noCommand (m : Board p []) (i k t : Nat) : ¬Issued m i k t := by
  rintro ⟨n,j,b,u,_,_,_,_,h,_⟩
  have a : (current p [] i).tape=[] := by
    rw [current,Siren.freeze (c:=Siren.start p []) rfl]
    rfl
  rw [a] at h
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower
