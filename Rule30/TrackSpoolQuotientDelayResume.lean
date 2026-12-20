import Rule30.TrackSpoolQuotientDelayAlarm
import Rule30.TrackSpoolQuotientDelayTrial

/-!
The entire detector installation survives through any early edit east
of its seam. This covers all the later observations, including infinite
silence. The intervened run needs no new receiver.
-/
namespace Rule30.TrackSpool.Quotient.Delay
open HiddenFollow.Phase
open LampStop.Octave
open LampStop.Octave.Meter (Receiver)
open Ruler (frame)

variable {x y : Row} {j : Int} {t r P T : Nat}
variable {s : State} {v : List Wander.Cmd}

theorem patch (w : List Tally.Section) (h : Tally.Placed x j P w)
    (a : ∀i,i<j-↑(Tally.width w) → x i=y i) (i : Int) (l : i<j) :
    x i=Tally.patch y j P w i := by
  induction w generalizing j P with
  | nil => exact a _ (by rw [Tally.width];omega)
  | cons u w ih =>
    rw [Tally.Placed] at h
    rw [Tally.patch]
    dsimp only
    split
    · rename_i e
      have z : j-↑u.size-↑(Tally.width w)=j-↑(Tally.width (u::w)) := by
        rw [Tally.width];omega
      exact ih h.2 (fun n d => a n (by omega)) e
    have z := h.1 (i-(j-↑u.size)).toNat (by omega)
    rwa [show j-↑u.size+↑(i-(j-↑u.size)).toNat=i by omega] at z

theorem waiting (h : Receiver x j T v P) (a : Bridge.Arrival x j P s t)
    (m : r≤t) (n : r≤T) (e : ∀i,i<j+↑r → y i=run x r i) :
    Receiver y (j+↑r) (T-r) v (P+r) := by
  have l := h.fit
  have c := h.cold.wait (t:=r) (q:=P+r) (fun i z => a.1 i (by omega)) rfl
  have g := Wander.move (y:=run x r) (k:=↑r) c (fun _ => rfl)
  have b := (Watch.clock a h.cold).2
  rw [l] at b
  have f : j+↑r-↑(Wander.space v)-1194= -519-↑(T-r:Nat) := by omega
  refine ⟨patch _ (g.congr (fun i l => (e i l).symm)) ?_,f,by have := h.east;omega⟩
  rw [(Wander.sizes v).2.2,show j+↑r-↑(Wander.space v+1194:Nat)= -519-↑(T-r:Nat) by omega]
  intro i z
  rw [e _ (by omega)]
  let p := P+Wander.shift v+13
  let q := P+r+Wander.shift v+13
  have c1 : (p+r)%34=q%34 := by unfold p q;omega
  apply Grid.Revisit.PhaseCounter.Dock.restore (p:=p) (j:= -519-↑(T-r:Nat)) (d:=r) _ _ i z
  · intro k u
    rw [h.cover _ (by omega),show T=r+(T-r) by omega,Watch.split_cover p q _ _ c1,
      Nat.add_sub_cancel_left]
  intro k u
  rw [show (-519:Int)-↑(T-r:Nat)-↑r= -519-↑T by omega]
  exact b _ (by omega)

end Rule30.TrackSpool.Quotient.Delay
