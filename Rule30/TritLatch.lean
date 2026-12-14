import Rule30.LatchLaunch
import Rule30.PacketPrograms

/-!
Connect either of two canonical trit states at sites 1 through 16 to the
stationary register. The transition uses a common left half-line.
-/

namespace Rule30.TritLatch
open Latched Packet Center Center.Reverse Center.Cycle

def stateBit (b : Bool) : Fin 3 := if b then 1 else 0

def pulse : Detector := ⟨-6,[false,false,true,false,true,false,true,true],by decide⟩

def linker : List Bool :=
  [true,true,false,true,false,false,true,false,false,false,true,
   false,false,false,true,false,true,true,true,true,true]

theorem pulse_bit {x : Row} (h : pulse.fires x) (i : Nat) (hi : i<8) :
    (0xd4:Nat).testBit i=x (-6+(i:Int)) := by
  have check : ∀ k : Fin 8, (0xd4:Nat).testBit k.val=pulse.pattern.get k := by
    decide +kernel
  exact (check ⟨i,hi⟩).trans (h ⟨i,hi⟩).symm

private theorem pulse_iff (x : Row) :
    pulse.fires x ↔ x (-6)=false ∧ x (-5)=false ∧ x (-4)=true ∧ x (-3)=false ∧
      x (-2)=true ∧ x (-1)=false ∧ x 0=true ∧ x 1=true := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩,h ⟨3,by decide⟩,
      h ⟨4,by decide⟩,h ⟨5,by decide⟩,h ⟨6,by decide⟩,h ⟨7,by decide⟩⟩
  · rintro ⟨a,b,c,d,e,f,g,h⟩ ⟨v,hv⟩
    change v<8 at hv
    match v with
    | 0 => exact a
    | 1 => exact b
    | 2 => exact c
    | 3 => exact d
    | 4 => exact e
    | 5 => exact f
    | 6 => exact g
    | 7 => exact h
    | _+8 => omega

private theorem phase : ∀ j : Fin 17, ∀ b : Bool,
    (col 6 j.val=false ∧ col 5 j.val=false ∧ col 4 j.val=true ∧ col 3 j.val=false ∧
     col 2 j.val=true ∧ col 1 j.val=false ∧ col 0 j.val=true ∧ Latched.read (answer b) j.val=true)
    ↔ j.val=0 ∧ b=true := by decide +kernel

variable {x : Row} {b : Bool} {t : Nat}

theorem restored (h : Ready x b t) : pulse.fires x ↔ t%17=0 ∧ b=true := by
  have m (j : Nat) : col j t = col j (t%17) := by simp only [col,Latched.read,Nat.mod_mod]
  have e (j : Nat) := (h.1 j).trans (m j)
  have k : x 1=Latched.read (answer b) (t%17) := by rw [h.sample];simp only [Latched.read,Nat.mod_mod]
  rw [pulse_iff]
  have e6 : x (-6)=col 6 (t%17) := e 6
  have e5 : x (-5)=col 5 (t%17) := e 5
  have e4 : x (-4)=col 4 (t%17) := e 4
  have e3 : x (-3)=col 3 (t%17) := e 3
  have e2 : x (-2)=col 2 (t%17) := e 2
  have e1 : x (-1)=col 1 (t%17) := e 1
  have e0 : x 0=col 0 (t%17) := e 0
  rw [e6,e5,e4,e3,e2,e1,e0,k]
  exact phase ⟨t%17,by omega⟩ b

private def piece (b : Bool) := trit.state (stateBit b) &&& (2^13-1)

private theorem input (h : Has x 1 16 (trit.state (stateBit b))) :
    word x (0+1) 13=piece b := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [piece,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  by_cases lt : k<13
  · rw [word_bit _ _ lt,h _ (by omega),decide_eq_true lt,Bool.and_true]
    rfl
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _)
    (Nat.pow_le_pow_right (by decide) (by omega))),
    decide_eq_false lt,Bool.and_false]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem check : ∀ b : Bool,
    (guard (target b) linker).testBit (piece b)=true := by decide +kernel

theorem convert (p : Program x linker) (h : Has x 1 16 (trit.state (stateBit b))) :
    Emits x linker ∧ Ready (run x 21) b 0 := by
  have m : Member x 0 13 (guard (target b) linker) := by
    rw [Member,input h]
    exact check _
  obtain ⟨e,u,v⟩ := guarded p m
  exact ⟨e,enter u v⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem avoids : ∀ j : Fin 21,
    ¬(tape (linker.drop j.val) 6=false ∧ tape (linker.drop j.val) 5=false ∧
      tape (linker.drop j.val) 4=true ∧ tape (linker.drop j.val) 3=false ∧
      tape (linker.drop j.val) 2=true ∧ tape (linker.drop j.val) 1=false ∧
      tape (linker.drop j.val) 0=true) := by decide +kernel

theorem quiet (p : Program x linker) (e : Emits x linker)
    (lt : t<21) : ¬pulse.fires (run x t) := by
  have u := p.skip (n:=t) (fun j hj => (e j (by change j<21;omega)).2) (by change t≤21;omega)
  rw [pulse_iff]
  rintro ⟨a,b,c,d,f,g,h,_⟩
  exact avoids ⟨t,lt⟩ ⟨(u 6).symm.trans a,(u 5).symm.trans b,(u 4).symm.trans c,
    (u 3).symm.trans d,(u 2).symm.trans f,(u 1).symm.trans g,(u 0).symm.trans h⟩

theorem dock (p : Program x linker) (h : Has x 1 16 (trit.state (stateBit b))) (t : Nat) :
    pulse.fires (run x t) ↔ 21≤t ∧ (t-21)%17=0 ∧ b=true := by
  obtain ⟨e,r⟩ := convert p h
  by_cases lt : t<21
  · simp [quiet p e lt,Nat.not_le_of_gt lt]
  have m := restored (r.run (t-21))
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt lt)] at m
  simpa [Nat.le_of_not_lt lt] using m

theorem before (p : Program (step x) linker) : ¬pulse.fires x := by
  rw [pulse_iff]
  rintro ⟨_,_,_,a,b,c,_,_⟩
  have u : step x (-2)=false := p 2 |>.trans (by decide +kernel)
  rw [step,show (-2:Int)-1= -3 by decide,show (-2:Int)+1= -1 by decide,a,b,c] at u
  contradiction

end Rule30.TritLatch
