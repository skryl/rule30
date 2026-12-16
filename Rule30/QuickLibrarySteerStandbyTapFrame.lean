import Rule30.QuickLibrarySteerStandbyAlarm

namespace Rule30.Quick.Seven.Library.Steer.Standby.Tap
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! A receiver with no interventions. Only sites 0 and 1
are configured to the east of the clock. Site 2 is a raw input. -/

structure Head (x : Row) : Prop where
  west : West x 0
  zero : x 0=true
  one : x 1=false

def page : Nat → Nat × List Nat
  | 0 => (3,[0x5])
  | 1 => (3,[0x4])
  | 2 => (3,[0x6])
  | 3 => (4,[0x2,0xa])
  | 4 => (6,[0x6,0xa,0x1a,0x1e,0x26,0x2a,0x36,0x3a,0x3e])
  | 5 => (6,[0x2,0xa,0x12,0x1a,0x22,0x2a,0x3a])
  | 6 => (7,[0x6,0xa,0x1a,0x2a,0x36,0x3e,0x46,0x4a,0x5a,0x5e,0x66,0x6a,0x76,0x7a,0x7e])
  | 7 => (6,[0x2,0xa,0x12,0x1a,0x2a,0x3a])
  | 8 => (7,[0x6,0xa,0x1a,0x2a,0x3e,0x46,0x4a,0x5a,0x5e,0x66,0x6a,0x7a,0x7e])
  | 9 => (6,[0x2,0xa,0x1a,0x2a,0x3a])
  | 10 => (5,[0x7,0xb,0x1b])
  | 11 => (4,[0x8])
  | 12 => (3,[0x5])
  | 13 => (3,[0x4])
  | 14 => (3,[0x6])
  | 15 => (3,[0x2])
  | 16 => (4,[0x7,0xb,0xf])
  | 17 => (3,[0x0])
  | 18 => (2,[0x1])
  | _ => (0,[])

def check (t : Nat) :=
  let n := (page t).1
  let p := page (t+1)
  let b := (film .latched).testBit t
  decide (0<n) && (drive t || !b) &&
    (page t).2.all fun z =>
      decide (z.testBit 0=b) &&
      Cone.anyOf (n+1) ((drive t).toNat ||| (z <<< 1)) 1 p.1 p.2

theorem checked : ∀t : Fin 18,check t.val=true := by decide +kernel

structure Mark (x : Row) (t : Nat) : Prop where
  west : West x t
  label : ∃z∈(page t).2,Has x 0 (page t).1 z

variable {x : Row} {t : Nat}

theorem Mark.next (h : Mark x t) (e : t<18) :
    x 0=(film .latched).testBit t ∧ Mark (Rule30.step x) (t+1) := by
  obtain ⟨z,p,a⟩ := h.label
  have g := checked ⟨t,e⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at g
  obtain ⟨b,u⟩ := g.2 z p
  have m := a 0 g.1.1
  rw [Int.natCast_zero,Int.add_zero,b] at m
  refine ⟨m.symm,tick h.west (by rw [←m];exact g.1.2),?_⟩
  have v := Cone.choices (prefixOne h.west a) u
  rwa [show (-1:Int)+↑(1:Nat)=0 by decide] at v

theorem Head.visit (h : Head x) (q : x 2=true) (t : Nat) (l : t≤18) :
    Mark (run x t) t := by
  induction t with
  | zero =>
    refine ⟨h.west,5,List.mem_cons_self,?_⟩
    change Has x 0 3 5
    intro i e
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact h.zero.symm
    · exact h.one.symm
    exact q.symm
  | succ t ih => exact ((ih (by omega)).next l).2

theorem Head.site (h : Head x) (q : x 2=true) (t : Nat) (l : t<18) :
    run x t 0=(film .latched).testBit t := ((h.visit q t (by omega)).next l).1

theorem Head.next (h : Head x) (q : x 2=true) :
    Head (run x 18) := by
  have a := h.visit q 18 (by decide)
  have p : Has (run x 18) 0 2 1 := by
    have g : ∃z∈[1],Has (run x 18) 0 2 z := a.label
    simpa using g
  exact ⟨west0 _ a.west,(p 0 (by decide)).symm,(p 1 (by decide)).symm⟩

theorem Head.low (h : Head x) (q : x 2=false) :
    run x 2 0=true ∧ run x 4 0=true := by
  have a : Has x (-4) 7 28 := by
    intro k l
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.west 3).symm
    · exact (h.west 2).symm
    · exact (h.west 1).symm
    · exact (h.west 0).symm
    · exact h.zero.symm
    · exact h.one.symm
    exact q.symm
  have d : Has x (-2) 5 7 := by
    intro k l
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact (h.west 1).symm
    · exact (h.west 0).symm
    · exact h.zero.symm
    · exact h.one.symm
    exact q.symm
  have e := Cone.choices (t:=4) (m:=1) (s:=[1]) a (by decide +kernel)
  have f := Cone.choices (t:=2) (m:=1) (s:=[1]) d (by decide +kernel)
  simp only [List.mem_singleton,exists_eq_left] at e f
  exact ⟨(f 0 (by decide)).symm,(e 0 (by decide)).symm⟩

end Rule30.Quick.Seven.Library.Steer.Standby.Tap
