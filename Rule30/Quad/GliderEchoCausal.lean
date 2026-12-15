import Rule30.Quad.GliderEchoWait

/-! A diagnostic orbit replaces exactly the selector cell at the
turn. Its value alone determines whether the later line ever fires.
The main first-return result in GliderEchoLine uses no intervention. -/
namespace Rule30.Quad.Glider.Echo
open Ruler (frame add)
open Packet Choice

def edit (m : Nat) (b v : Bool) :=
  Courier.set (frame (seed m b) (launchTime m)) (port m+5) v

def experiment (m : Nat) (b v : Bool) (i s : Nat) :=
  if clockAt i s<launchTime m then sample (seed m b) i s
  else frame (edit m b v) (clockAt i s-launchTime m) (bus 0 i-29)

theorem only_one (m : Nat) (b v : Bool) (k : Int) :
    edit m b v (k-↑(launchTime m)) =
      if k=launchSite m then v else run (seed m b) (launchTime m) k := by
  rw [edit,Courier.set,frame,Int.sub_add_cancel]
  have h := release_bit m
  simp only [show (k-↑(launchTime m)=port m+5) ↔ (k=launchSite m) by omega]

theorem unmodified (m : Nat) (b : Bool) (i s : Nat) :
    experiment m b (!b) i s=sample (seed m b) i s := by
  have eq : edit m b (!b)=frame (seed m b) (launchTime m) := by
    funext k
    rw [edit,Courier.set]
    split
    next e =>
      rw [e,frame,release_bit]
      exact (deviation m b).2.symm
    rfl
  rw [experiment,eq]
  split
  · rfl
  next h =>
    rw [←add,show launchTime m+(clockAt i s-launchTime m)=clockAt i s by omega,moving]

theorem speed (m i : Nat) (e : m<i) :
    point i m<launchSite m ∧ launchSite m-point i m<↑(clockAt i m)-↑(launchTime m) := by
  unfold point launchSite clockAt launchTime
  omega

theorem response (m : Nat) (b v : Bool) (i s : Nat)
    (e : s≤i) (a : s=m → m<i) (w : v=false → s≤m) :
    experiment m b v i s = ((!v) && (s==m)) := by
  rw [experiment]
  split
  next h =>
    have u : s<m := by unfold clockAt launchTime at h;omega
    rw [receive m b i s e (fun _ => Nat.le_of_lt u)]
    rw [show (s==m)=false by simp [Nat.ne_of_lt u],Bool.and_false,Bool.and_false]
  next h =>
    have u : m<i := by unfold clockAt launchTime at h;omega
    let n := i-m-1
    have z := change (send m b) v
    change After (edit m b v) (port m-3760) v at z
    rw [show bus 0 i=bus (port m-3760) n by unfold bus port site n;omega]
    by_cases atArrival : s=(if v then i else m)
    · rw [show clockAt i s-launchTime m=time v+stamp wire (!v) n+2148 by
        rw [stamp,(straight (!v) n).2]
        unfold clockAt launchTime time n
        cases v <;> simp at * <;> omega,handoff z]
      cases v
      · simpa using atArrival
      rfl
    have f : s<(if v then i else m) := by cases v <;> simp at * <;> omega
    rw [rest z (by
      rw [stamp,(straight (!v) n).2]
      unfold clockAt launchTime time n at *
      cases v <;> simp at * <;> omega)
      (by unfold clockAt launchTime n at *;omega)]
    cases v
    · simp [show s≠m by simpa using atArrival]
    rfl

namespace Line

theorem beyond (l : Line) (m : Nat) (e : l.d≤m) : m<l.station m := by
  have f : 0<m/l.d := (Nat.le_div_iff_mul_le l.positive).2 (by simpa using e)
  have g := Nat.mul_lt_mul_of_pos_right l.faster f
  have h := Nat.mod_add_div m l.d
  unfold station
  omega

theorem causal (l : Line) (m : Nat) (e : l.d≤m) (b v : Bool) :
    (∀ s<m,experiment m b v (l.station s) s=false) ∧
    experiment m b v (l.station m) m=(!v) ∧
    ((∃ s,experiment m b v (l.station s) s=true) ↔ v=false) := by
  have h (s : Nat) (w : v=false → s≤m) := response m b v (l.station s) s
    (l.ahead s) (fun a => by rw [a];exact l.beyond m e) w
  have hit : experiment m b v (l.station m) m=(!v) := by rw [h m (by simp)];simp
  refine ⟨?_,hit,?_⟩
  · intro s u
    rw [h s (fun _ => Nat.le_of_lt u)]
    simp [Nat.ne_of_lt u]
  constructor
  · rintro ⟨s,a⟩
    cases v
    · rfl
    rw [h s (by simp)] at a
    contradiction
  intro a
  exact ⟨m,by rw [hit,a];rfl⟩

end Line
end Rule30.Quad.Glider.Echo
