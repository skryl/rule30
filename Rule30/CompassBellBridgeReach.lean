import Rule30.CompassBellBridgeLaunch

/-!
For a marked one, how far can a pair wait to the west of the
trigger? The whole tape beyond that one has no effect on the range.
Even the longest possible contact is shorter than one thirteenth
of the seed age. This rules out serving a fixed absolute site by
increasing the length of the blank corridor on this encoding.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Bridge
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open StationGap (Reads)

theorem exists_period (d : Nat) (lo : 12≤d) : ∃ k, Period d (416*2^k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le lo
  induction m with
  | zero => exact ⟨0,phase⟩
  | succ m ih =>
    obtain ⟨k,e⟩ := ih (by omega)
    rcases e.more (by omega) with a|a
    · exact ⟨k,a⟩
    refine ⟨k+1,?_⟩
    rw [show 416*2^(k+1)=2*(416*2^k) by
      rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm (416*2^k) 2]]
    exact a

def cycle (j : Nat) := 416*unit j

variable (p : Target) (z j : Nat) (w : Word) {d : Nat}

theorem range_exact (lo : 12≤d) :
    test (frame seed (time p z j w)) d ↔ marked p j w ∧ Clear (cycle j) d := by
  obtain ⟨k,h⟩ := exists_period d lo
  have a : 416*2^k ∣ cycle j ↔ k≤6*j := by
    unfold cycle unit
    constructor
    · intro c
      have e := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<416) c
      exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
        (Nat.le_of_dvd (Nat.two_pow_pos _) e)
    intro e
    obtain ⟨n,v⟩ := Nat.pow_dvd_pow 2 e
    rw [v]
    exact ⟨n,(Nat.mul_assoc ..).symm⟩
  rw [qualified p z j w h,h,a,and_comm]

private theorem long (h : marked p j w) : 169≤Port.body p z j w+1 := by
  obtain ⟨m,b⟩ := h
  cases w with
  | nil => contradiction
  | cons a w =>
    rw [List.head?_cons,Option.some.injEq] at b
    subst a
    rw [Port.body]
    cases w with
    | nil =>
      have r : armed p j=true := decide_eq_true m
      rw [digit,cost,delta,r,List.head?_nil,preview,charge,base,Port.body,Port.terminal,
        reverse]
      cases odd j <;> simp <;> omega
    | cons b v =>
      rw [Port.body]
      have e := (Port.shape p z (j+1+1) v).1
      have f := (Port.terminal_range z (j+1+1)).1
      omega

theorem distance (lo : 12≤d) (h : test (frame seed (time p z j w)) d) :
    d/2<cycle j ∧ 13*cycle j≤time p z j w := by
  obtain ⟨a,g⟩ := (range_exact p z j w lo).mp h
  have b := g.bound (Nat.mul_pos (by decide) (positive j))
  refine ⟨by omega,?_⟩
  have c := Nat.mul_le_mul_left (unit j) (long p z j w a)
  rw [time,Port.launch,cycle]
  omega

/-- Even an adaptive choice of packet width d cannot use this
particular passage to keep a receiver at one absolute location. -/
theorem limit (s t : Nat) (i : Int) (launch : s+t=time p z j w)
    (aligned : i=↑t-↑(d/2)) (lo : 12≤d)
    (h : Reads (run (frame seed s) t) i d) : 12*↑t<(s:Int)+13*i := by
  rw [aligned,sensors,launch,←channel] at h
  have e := distance p z j w lo h
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Bridge
