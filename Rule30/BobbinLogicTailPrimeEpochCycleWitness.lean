import Rule30.BobbinLogicTailPrimeEpochCycleRun
import Rule30.BobbinRelayRailCountFeed

/-!
A finite separating operand for any two different commands. It is
enough to use at most twice the instruction duration in data bits,
blank thereafter. Likewise noncommutation is already visible on a
finite register of at most four times that duration.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle
open RingScan Carry
open Fifteen.Branch.Pick.Short.Growth
open Shadow.Control
open Ruler (frame)

set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x : Row} {r p k i j : Nat}

private theorem recover (u v : Trace) (l : u.length=v.length)
    (h : ∀s : Tape,∀n<2*u.length,fillTrace u.reverse s n=fillTrace v.reverse s n) : u=v := by
  induction u generalizing v with
  | nil => exact (List.eq_nil_of_length_eq_zero l.symm).symm
  | cons a u ih =>
    cases v with
    | nil => simp at l
    | cons b v =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      simp only [List.reverse_cons,History.last,List.length_cons] at h
      have eq : a=b := by
        have f := History.travels (History.initial a) u.reverse
        have g := History.travels (History.initial b) v.reverse
        rw [List.length_reverse] at f g
        rw [←l] at g
        have m := f.1.symm.trans ((h _ _ (by omega)).trans g.1)
        have n := f.2.1.symm.trans ((h _ _ (by omega)).trans g.2.1)
        cases a <;> cases b <;> first | rfl | contradiction
      subst b
      have q : u=v := by
        apply ih _ l
        intro s n hn
        simpa only [Repeat.fillSend] using h (send a s) n (by omega)
      rw [q]

theorem bounded {u v : Trace} (l : u.length=v.length) (ne : u≠v) :
    ∃s : Tape, (∀n≥2*u.length,s n=false) ∧
      ∃n<2*u.length,fillTrace u s n≠fillTrace v s n := by
  apply Classical.byContradiction
  intro f
  have h : ∀s : Tape,∀n<2*u.length,fillTrace u s n=fillTrace v s n := by
    intro s n hn
    let t := fun i => if i<2*u.length then s i else false
    have a : ∀i<2*u.length,s i=t i := fun _ g => (if_pos g).symm
    rw [Counter.fillLocalMany a u n hn,Counter.fillLocalMany a v n hn]
    exact Classical.byContradiction fun q =>
      f ⟨t,fun _ g => if_neg (Nat.not_lt.mpr g),n,hn,q⟩
  have e := recover u.reverse v.reverse (by simpa using l) (by simpa using h)
  exact ne (by simpa using congrArg List.reverse e)

theorem Drive.witness (h : Drive x r p k) (a : i<2^(k+1)) (b : j<2^(k+1))
    (l : i≠j) :
    ∃s : Tape, (∀n≥2*duration p k,s n=false) ∧ ∃n<2*duration p k,
      tail (frame (install x r p i s) (duration p k)) r n≠
      tail (frame (install x r p j s) (duration p k)) r n := by
  have z := bounded (u:=code x r p k i) (v:=code x r p k j)
    (by rw [code,code,span,span]) (fun q => l (h.unique a b q))
  have v : (code x r p k i).length=duration p k := span _ _ _ _
  rw [v] at z
  obtain ⟨s,g,n,u,e⟩ := z
  exact ⟨s,g,n,u,by rw [h.call,h.call,suffix,suffix];exact e⟩

theorem Drive.order (h : Drive x r p k) (a : i<2^(k+1)) (b : j<2^(k+1))
    (l : i≠j) :
    ∃s : Tape, (∀n≥4*duration p k,s n=false) ∧ ∃n<4*duration p k,
      action x r p k i (action x r p k j s) n≠
      action x r p k j (action x r p k i s) n := by
  have q : (code x r p k i).length=(code x r p k j).length := by
    rw [code,code,span,span]
  have z := bounded (u:=code x r p k i ++ code x r p k j)
    (v:=code x r p k j ++ code x r p k i)
    (by rw [List.length_append,List.length_append,q])
    (fun e => l (h.unique a b (List.append_inj e q).1))
  have v : 2*(code x r p k i ++ code x r p k j).length=4*duration p k := by
    rw [List.length_append,code,code,span,span];omega
  rw [v] at z
  obtain ⟨s,g,n,u,e⟩ := z
  rw [joined,joined] at e
  exact ⟨s,g,n,u,e⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle
