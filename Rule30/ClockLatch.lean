import Rule30.TritProgram
import Rule30.ZeroTest

/-!
An eight-cell readout for the equality and inequality branches of the
scheduled countdown clock. The first seven cells supply a common strobe.
-/
namespace Rule30.ClockLatch
open Packet Latched TritLatch

def Flag (x : Row) (j : Int) := Has x j 7 0x54

def alarm (b : Bool) : Detector :=
  ⟨-6,[false,false,true,false,true,false,true,b],by simp⟩

variable {x : Row} {b a : Bool} {t : Nat}

private theorem flag_iff (x : Row) : Flag x (-6) ↔
    x (-6)=false ∧ x (-5)=false ∧ x (-4)=true ∧ x (-3)=false ∧
      x (-2)=true ∧ x (-1)=false ∧ x 0=true := by
  constructor
  · intro h
    exact ⟨(h 0 (by decide)).symm,(h 1 (by decide)).symm,(h 2 (by decide)).symm,
      (h 3 (by decide)).symm,(h 4 (by decide)).symm,(h 5 (by decide)).symm,
      (h 6 (by decide)).symm⟩
  · rintro ⟨a,b,c,d,e,f,g⟩ i hi
    match i with
    | 0 => exact a.symm
    | 1 => exact b.symm
    | 2 => exact c.symm
    | 3 => exact d.symm
    | 4 => exact e.symm
    | 5 => exact f.symm
    | 6 => exact g.symm
    | _+7 => omega

theorem alarm_iff (x : Row) (b : Bool) : (alarm b).fires x ↔ Flag x (-6) ∧ x 1=b := by
  rw [flag_iff]
  constructor
  · intro h
    exact ⟨⟨h ⟨0,by simp [alarm]⟩,h ⟨1,by simp [alarm]⟩,h ⟨2,by simp [alarm]⟩,h ⟨3,by simp [alarm]⟩,
      h ⟨4,by simp [alarm]⟩,h ⟨5,by simp [alarm]⟩,h ⟨6,by simp [alarm]⟩⟩,h ⟨7,by simp [alarm]⟩⟩
  · rintro ⟨⟨a,b,c,d,e,f,g⟩,h⟩ ⟨i,hi⟩
    change i<8 at hi
    match i with
    | 0 => exact a
    | 1 => exact b
    | 2 => exact c
    | 3 => exact d
    | 4 => exact e
    | 5 => exact f
    | 6 => exact g
    | 7 => exact h
    | _+8 => omega

private theorem phase : ∀ j : Fin 17,
    (col 6 j.val=false ∧ col 5 j.val=false ∧ col 4 j.val=true ∧ col 3 j.val=false ∧
     col 2 j.val=true ∧ col 1 j.val=false ∧ col 0 j.val=true) ↔ j.val=0 := by
  decide +kernel

theorem report (h : Ready x b t) (a : Bool) :
    (alarm a).fires x ↔ t%17=0 ∧ b=a := by
  have e (j : Nat) : x (-(j:Int))=col j (t%17) := by
    rw [h.1]
    simp only [col,Latched.read,Nat.mod_mod]
  have m : Flag x (-6) ↔ t%17=0 := by
    rw [flag_iff]
    have e6 : x (-6)=col 6 (t%17) := e 6
    have e5 : x (-5)=col 5 (t%17) := e 5
    have e4 : x (-4)=col 4 (t%17) := e 4
    have e3 : x (-3)=col 3 (t%17) := e 3
    have e2 : x (-2)=col 2 (t%17) := e 2
    have e1 : x (-1)=col 1 (t%17) := e 1
    have e0 : x 0=col 0 (t%17) := e 0
    rw [e6,e5,e4,e3,e2,e1,e0]
    exact phase ⟨t%17,by omega⟩
  rw [alarm_iff,m]
  by_cases z : t%17=0
  · have u : x 1=b := by rw [h.sample,Latched.read,z];cases b <;> rfl
    rw [u]
  simp [z]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem avoids : ∀ j : Fin 21,
    ¬(tape (linker.drop j.val) 6=false ∧ tape (linker.drop j.val) 5=false ∧
      tape (linker.drop j.val) 4=true ∧ tape (linker.drop j.val) 3=false ∧
      tape (linker.drop j.val) 2=true ∧ tape (linker.drop j.val) 1=false ∧
      tape (linker.drop j.val) 0=true) := by decide +kernel

theorem quiet (p : Program x linker) (e : Emits x linker)
    (lt : t<21) : ¬Flag (run x t) (-6) := by
  have u := p.skip (n:=t) (fun j hj => (e j (by change j<21;omega)).2) (by change t≤21;omega)
  rw [flag_iff]
  rintro ⟨a,b,c,d,f,g,h⟩
  exact avoids ⟨t,lt⟩ ⟨(u 6).symm.trans a,(u 5).symm.trans b,(u 4).symm.trans c,
    (u 3).symm.trans d,(u 2).symm.trans f,(u 1).symm.trans g,(u 0).symm.trans h⟩

theorem readout (p : Program x linker) (h : Has x 1 16 (trit.state (stateBit b)))
    (a : Bool) (t : Nat) :
    (alarm a).fires (run x t) ↔ 21≤t ∧ (t-21)%17=0 ∧ b=a := by
  obtain ⟨e,r⟩ := convert p h
  by_cases lt : t<21
  · simp [alarm_iff,quiet p e lt,Nat.not_le_of_gt lt]
  have m := report (r.run (t-21)) a
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt lt)] at m
  simpa [Nat.le_of_not_lt lt] using m

theorem penultimate (p : Program (run x 2) linker) : ¬Flag x (-6) := by
  intro hit
  have u := Packet.Has.after (m:=3) hit 2 (by decide)
  have c : run x 2 (-2)=true := (u 2 (by decide)).symm.trans (by decide +kernel)
  have d : run x 2 (-2)=false := (p 2).trans (by decide +kernel)
  exact Bool.false_ne_true (d.symm.trans c)

theorem final (p : Program (run x 1) linker) : ¬Flag x (-6) := by
  intro hit
  have u := Packet.Has.after (m:=5) hit 1 (by decide)
  have c : run x 1 (-2)=true := (u 3 (by decide)).symm.trans (by decide +kernel)
  have d : run x 1 (-2)=false := (p 2).trans (by decide +kernel)
  exact Bool.false_ne_true (d.symm.trans c)

end Rule30.ClockLatch
