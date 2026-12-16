import Rule30.CanalAncestryDepth

/-! After sixteen quiet ticks, a moving source can force the very next
station report from any phase of the period. From phase four onward
the small input condition is also necessary. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
open Ancestry
namespace Window

def gate (p : Nat) (a b c d e f g h : Bool) :=
  match p with
  | 0 => (!d && e) || (!f && (!d || !e))
  | 1 => d ^^ e
  | 2 => !d && (e || f)
  | 3 => (c && (d || e)) || (!d && e)
  | 4 => !d || (!e && !f && (g || h))
  | 5 => c || (e && (f || g))
  | 6 => b || (!e && !f)
  | 7 => !c || e
  | 8 => b || !d
  | 9 => !c
  | 10 => b
  | 11 => a
  | 12 => !e && (f || !g)
  | _ => false

def sense (x : Row) (b : Int) (p : Nat) :=
  gate (p%13) (x (b+1)) (x (b+2)) (x (b+3)) (x (b+4))
    (x (b+5)) (x (b+6)) (x (b+7)) (x (b+8))

def delay (p : Nat) := (24-p%13)%13

private def successor (p : Nat) (a b c d e f g h i : Bool) :=
  gate ((p+1)%13) (localRule (clock p) a b) (localRule a b c)
    (localRule b c d) (localRule c d e) (localRule d e f)
    (localRule e f g) (localRule f g h) (localRule g h i)

set_option maxHeartbeats 5000000 in
private theorem table : ∀ p : Fin 13, ∀ a b c d e f g h i : Bool,
    16 ≤ depth p.val a b c d e → p.val ≠ 11 →
    (clock p.val=false → a=false) ∧
    (gate p.val a b c d e f g h=true → successor p.val a b c d e f g h i=true) ∧
    (4≤p.val → p.val<11 → gate p.val a b c d e f g h=successor p.val a b c d e f g h i) :=
  by decide +kernel

variable {x : Row} {b : Int} {p t n : Nat}

theorem transition (l : Lower x b p) (d : 16≤bound x b p) (e : p%13≠11) :
    ¬hit x b ∧
    (sense x b p=true → sense (step x) b (p+1)=true) ∧
    (4≤p%13 → p%13<11 → sense x b p=sense (step x) b (p+1)) := by
  have h := table ⟨p%13,by omega⟩ (x (b+1)) (x (b+2)) (x (b+3))
    (x (b+4)) (x (b+5)) (x (b+6)) (x (b+7)) (x (b+8)) (x (b+9))
    (by simpa only [depth,Nat.mod_mod] using d) e
  simp only [successor,clock,Nat.mod_mod,show (p%13+1)%13=(p+1)%13 by omega] at h
  constructor
  · rintro ⟨u,v⟩
    rw [l.current] at u
    exact Bool.false_ne_true ((h.1 u).symm.trans v)
  simp only [sense,step,show b+1-1=b by omega,l.current,Int.add_assoc,
    show b+2-1=b+1 by omega,show b+3-1=b+2 by omega,show b+4-1=b+3 by omega,
    show b+5-1=b+4 by omega,show b+6-1=b+5 by omega,show b+7-1=b+6 by omega,
    show b+8-1=b+7 by omega]
  exact h.2

private theorem step_iff (d : ¬hit x b) : First x b (n+1) ↔ First (step x) b n := by
  rw [show n+1=1+n by omega,First,First,run_add]
  constructor
  · rintro ⟨f,q⟩
    refine ⟨f,fun j l => ?_⟩
    have r := q (1+j) (by omega)
    rw [run_add] at r
    exact r
  rintro ⟨f,q⟩
  refine ⟨f,fun j l => ?_⟩
  cases j with
  | zero => exact d
  | succ j =>
    rw [Nat.add_comm,run_add]
    exact q j (by omega)

theorem remaining (l : Lower x b p) (d : 16≤bound x b p) (e : delay p=n) :
    (sense x b p=true → First x b n) ∧
    (4≤p%13 → p%13≤11 → First x b n → sense x b p=true) := by
  induction n generalizing x p with
  | zero =>
    have r : p%13=11 := by unfold delay at e; omega
    have z : x b=false := by rw [l.current,clock,r]; decide
    simp [sense,r,gate,First,hit,run,z]
  | succ n ih =>
    have a : p%13≠11 := by unfold delay at e; omega
    obtain ⟨dark,forward,exactly⟩ := transition l d a
    have v := progress l dark
    have h := ih (l.next dark) (by omega) (by unfold delay at *; omega)
    rw [step_iff dark]
    refine ⟨fun g => h.1 (forward g),?_⟩
    intro lo hi f
    rw [exactly lo (by omega)]
    exact h.2 (by omega) (by omega) f

theorem from_now (q : Quiet x b t) :
    First x b (t+n) ↔ First (run x t) b n := by
  rw [First,First,run_add]
  constructor
  · rintro ⟨f,h⟩
    refine ⟨f,fun j l => ?_⟩
    rw [←run_add]
    exact h _ (by omega)
  rintro ⟨f,h⟩
  refine ⟨f,fun j l => ?_⟩
  by_cases u : j<t
  · exact q j u
  rw [show j=t+(j-t) by omega,run_add]
  exact h (j-t) (by omega)

theorem signal (l : Lower x b p) (q : Quiet x b t) (e : 16≤t)
    (g : sense (run x t) b (p+t)=true) : First x b (t+delay (p+t)) := by
  have d := history l q
  exact (from_now q).mpr ((remaining (wall l q) (by omega) rfl).1 g)

theorem exact_window (l : Lower x b p) (q : Quiet x b t) (e : 16≤t)
    (u : 4≤(p+t)%13) (v : (p+t)%13≤11) :
    First x b (t+delay (p+t)) ↔ sense (run x t) b (p+t)=true := by
  have d := history l q
  exact ⟨fun f => (remaining (wall l q) (by omega) rfl).2 u v ((from_now q).mp f),signal l q e⟩

end Window
end Rule30.Coupler
