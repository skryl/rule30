import Rule30.QuickCone

/-!
Two cascaded NAND gates. Three individually addressed input bits feed
two passes. After twenty-four ticks the ordinary row presents both the
first result and the pending operand at the register. Higher inputs are
unrestricted. The same layout works at any later pass boundary.
-/
namespace Rule30.Quick.Chain

def seed (a b c : Bool) :=
  132619 + 16*a.toNat + 2048*b.toNat + 65536*(!c).toNat

abbrev Loaded (x : Nat) (a b c : Bool) := Agree x (seed a b c) 20

def initial (a b c : Bool) (w : Nat) := seed a b c ||| (w <<< 20)

theorem loaded (a b c : Bool) (w : Nat) : Loaded (initial a b c w) a b c :=
  Agree.of_or _ _ _

theorem apart (a b c : Bool) (w : Nat) (i : Int) :
    row (initial a b c w) i =
    if i=5 then a else if i=12 then b else if i=17 then !c
    else row (initial false false true w) i := by
  by_cases leftSide : i≤0
  · simp [row,left _ _ leftSide,show i≠5 by omega,show i≠12 by omega,show i≠17 by omega]
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [row,right,right]
  by_cases h : j<20
  · have p : ∀ u v t : Bool, ∀ k : Fin 20,
        (seed u v t).testBit k.val =
        if 1+↑k.val=(5:Int) then u else if 1+↑k.val=(12:Int) then v
        else if 1+↑k.val=(17:Int) then !t else (seed false false true).testBit k.val := by
      decide +kernel
    rw [loaded a b c w j h,loaded false false true w j h]
    exact p a b c ⟨j,h⟩
  have n : ∀ u v t : Bool, seed u v t<2^20 := by decide
  have f : ∀ u v t : Bool, (seed u v t).testBit j=false := fun u v t =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (n u v t)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [initial,Nat.testBit_or,f,show 1+↑j≠(5:Int) by omega,
    show 1+↑j≠(12:Int) by omega,show 1+↑j≠(17:Int) by omega]

abbrev Form (x : Nat) (a b c : Bool) :=
  Ready x ∧ mark x=false ∧ mark (word x 1)=false ∧ mark (word x 2)=(a && b) ∧
  enable (word x 3)=nand a b ∧
  (word x 3).testBit 2=false ∧ (word x 3).testBit 3=false ∧ (word x 3).testBit 4=c

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem finite (a b c : Bool) :
    let x := seed a b c
    Form x a b c ∧ 5≤width x 20 1 ∧ 5≤width x 20 2 ∧ 5≤width x 20 3 := by
  cases a <;> cases b <;> cases c <;> decide +kernel

variable {x : Nat} {a b c : Bool}

theorem form (h : Loaded x a b c) : Form x a b c := by
  obtain ⟨⟨r,u,v,w,p,q,g,k⟩,d,e,f⟩ := finite a b c
  refine ⟨h.ready (by decide) r,(h.mark (by decide)).trans u,
    ((h.width 1).mark d).trans v,((h.width 2).mark e).trans w,?_,?_,?_,?_⟩
  · exact (h.width 3 0 (by omega)).trans p
  · exact (h.width 3 2 (by omega)).trans q
  · exact (h.width 3 3 (by omega)).trans g
  exact (h.width 3 4 (by omega)).trans k

theorem staged (h : Loaded x a b c) :
    let y := run (row x) 24
    y 1=nand a b ∧ y 2=nand a b ∧ y 3=false ∧ y 4=false ∧ y 5=c := by
  obtain ⟨r,_,_,_,p,q,g,k⟩ := form h
  rw [show 24=8*3 by rfl,r.round]
  exact ⟨p,(r.stable 3).1.trans p,q,g,k⟩

theorem result (h : Loaded x a b c) :
    run (row x) 28 1=nand a b ∧
    run (row x) 30 1=(nand a b && c) ∧
    run (row x) 31 2=nand (nand a b) c ∧
    run (row x) 32 1=nand (nand a b) c ∧
    run (row x) 32 2=nand (nand a b) c := by
  obtain ⟨r,_,_,_,p,q,g,k⟩ := form h
  have op : operand (word x 3)=c := by simp [operand,q,g,k]
  have f : enable (word x 4)=nand (nand a b) c := by
    rw [show 4=3+1 by rfl,word,(r.stable 3).update,p,op]
  rw [show 28=8*3+4 by rfl,show 30=8*3+6 by rfl,show 31=8*3+7 by rfl,
    show 32=8*4 by rfl,r.phase _ _ (by decide),edge,r.phase _ _ (by decide),edge,
    r.phase _ _ (by decide),show (2:Int)=1+↑(1:Nat) by decide,right,r.round,
    (r.stable 3).logic.2.1,(r.stable 3).logic.2.2.2.1,(r.stable 3).at7.2]
  refine ⟨?_,?_,f,f,(r.stable 4).1.trans f⟩
  · simp [augend,addend,p,q,g,k,nand]
  simp [augend,addend,p,q,g,k]

theorem signals (h : Loaded x a b c) (t : Nat) (ht : t<32) :
    alarm.fires (run (row x) t) ↔
      (t=23 ∧ (a && b)=true) ∨ (t=31 ∧ (nand a b && c)=true) := by
  obtain ⟨r,s,u,v,p,q,g,k⟩ := form h
  have z : mark (word x 3)=(nand a b && c) := by simp [mark,operand,p,q,g,k]
  rw [r.readout,done]
  have e : t/8=0 ∨ t/8=1 ∨ t/8=2 ∨ t/8=3 := by omega
  rcases e with e|e|e|e
  · rw [e,show word x 0=x by rfl,s];simp;omega
  · rw [e,u];simp;omega
  · rw [e,v,show (t%8=7)=(t=23) by apply propext;omega]
    simp [show t≠31 by omega]
  rw [e,z,show (t%8=7)=(t=31) by apply propext;omega]
  simp [show t≠23 by omega]

theorem reached (r : Ready x) (n : Nat) (h : Loaded (word x n) a b c) (t : Nat) (ht : t<32) :
    alarm.fires (run (row x) (8*n+t)) ↔
      (t=23 ∧ (a && b)=true) ∨ (t=31 ∧ (nand a b && c)=true) := by
  rw [run_add,r.round]
  exact signals h _ ht

end Rule30.Quick.Chain
