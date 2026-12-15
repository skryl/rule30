import Rule30.TwoSixValveMuxWire

/-!
Operand and header reads, arithmetic gates, branch and output
are unchanged. Only the implementation of the comparisons and
phase updates differs.
-/
namespace Rule30.Two.Six.Valve.Mux
open Ray.Field (Board Calibrated)
open Ray (Table)
open Pipe (Port)
open Scout (Line Listen letter)

def Put (s : Board) (mode : Mode) (x y z : Nat) (u v : Port) :=
  let q := ALU.route mode x y z
  let start := s.after u.now
  Write s u (q.lo.time start) (q.result start) v

inductive Flow (s : Board) (o : Nat) (mode : Mode) :
    Port → Nat → Nat → Nat → Port → Prop where
  | last {x j : Nat} {u v : Port} : Put s mode x 0 0 u v → Flow s o mode u x j 0 v
  | more {x j k : Nat} {u v f : Port} {z : Line} :
      Listen s u z →
      Put s mode x (letter s u z o j) (Scout.next s u z o j k) u v →
      Flow s o mode v (letter s u z o j) (j+1) k f →
      Flow s o mode u x j (k+1) f

variable {s : Board} {u v p q : Port} {o x y z j k : Nat} {mode : Mode}

theorem Put.forward (h : Calibrated s) (e : PortRel s u p) (g : Scout.Put s mode x y z u v) :
    ∃ q, Put s mode x y z p q ∧ PortRel s v q := by
  unfold Scout.Put at g
  rw [e.2.1] at g
  exact Write.forward h e g

theorem Put.back (h : Calibrated s) (e : PortRel s u p) (g : Put s mode x y z p q) :
    ∃ v, Scout.Put s mode x y z u v ∧ PortRel s v q := by
  unfold Put at g
  rw [←e.2.1] at g
  exact Write.back h e g

theorem Flow.forward (h : Calibrated s) (e : PortRel s u p) (g : Scout.Flow s o mode u x j k v) :
    ∃ q, Flow s o mode p x j k q ∧ PortRel s v q := by
  induction g generalizing p with
  | last t =>
    obtain ⟨_,y,l⟩ := Put.forward h e t
    exact ⟨_,.last y,l⟩
  | more b t _ ih =>
    obtain ⟨_,y,l⟩ := Put.forward h e t
    obtain ⟨_,a,m⟩ := ih l
    rw [e.value,e.next] at y
    rw [e.value] at a
    exact ⟨_,.more (e.listen.mp b) y a,m⟩

theorem Flow.back (h : Calibrated s) (e : PortRel s u p) (g : Flow s o mode p x j k q) :
    ∃ v, Scout.Flow s o mode u x j k v ∧ PortRel s v q := by
  induction g generalizing u with
  | last t =>
    obtain ⟨_,y,l⟩ := Put.back h e t
    exact ⟨_,.last y,l⟩
  | more b t _ ih =>
    obtain ⟨_,y,l⟩ := Put.back h e t
    obtain ⟨_,a,m⟩ := ih l
    rw [←e.value,←e.next] at y
    rw [←e.value] at a
    exact ⟨_,.more (e.listen.mpr b) y a,m⟩

variable {m : Nat}

def Dispatch (s : Board) (p : Table m) (u v : Pipe.Unit m) :=
  ∃ z, Listen s u.port z ∧
    let q := Scout.branch s u.port z p u.pc u.first
    ∃ b r, Pass s u.port (Grid.block p q.1) b ∧
      Flow s (Ray.ROM.length m) q.2 b 0 u.first u.digits r ∧
      v=⟨r,q.1,u.first+u.digits+(m+3),u.digits+1⟩

def Related (s : Board) (u v : Pipe.Unit m) :=
  PortRel s u.port v.port ∧ u.pc=v.pc ∧ u.first=v.first ∧ u.digits=v.digits

variable {A B C D : Pipe.Unit m} {P : Table m}

theorem Related.branch (e : Related s A C) (P : Table m) (z : Line) :
    Scout.branch s A.port z P A.pc A.first=Scout.branch s C.port z P C.pc C.first := by
  have b : Scout.buffer s A.port z=Scout.buffer s C.port z := by
    funext j
    rw [Scout.buffer,Scout.buffer,e.1.1,e.1.2.1]
  simp only [Scout.branch,Scout.raw,Scout.echo,b,e.1.1,e.1.2.1,e.2.1,e.2.2.1]

theorem Related.report (e : Related s A C) (d : Bool) :
    Scout.Output s A d ↔ Scout.Output s C d := by
  simp only [Scout.Output,Scout.Listen,Scout.raw,Scout.buffer,e.1.1,e.1.2.1,e.2.2.1]

theorem Dispatch.forward (h : Calibrated s) (e : Related s A C) (g : Scout.Dispatch s P A B) :
    ∃ D, Dispatch s P C D ∧ Related s B D := by
  obtain ⟨z,b,_,_,x,t,rfl⟩ := g
  obtain ⟨_,y,l⟩ := Pass.forward h e.1 x
  obtain ⟨_,a,v⟩ := Flow.forward h l t
  rw [e.branch] at y
  rw [e.branch,e.2.2.1,e.2.2.2] at a
  refine ⟨_,⟨_,e.1.listen.mp b,_,_,y,a,rfl⟩,v,congrArg Prod.fst (e.branch P z),?_,?_⟩ <;>
    simp only [e.branch,e.2.2.1,e.2.2.2]

theorem Dispatch.back (h : Calibrated s) (e : Related s A C) (g : Dispatch s P C D) :
    ∃ B, Scout.Dispatch s P A B ∧ Related s B D := by
  obtain ⟨z,b,_,_,x,t,rfl⟩ := g
  obtain ⟨_,y,l⟩ := Pass.back h e.1 x
  obtain ⟨_,a,v⟩ := Flow.back h l t
  rw [←e.branch] at y
  rw [←e.branch,←e.2.2.1,←e.2.2.2] at a
  refine ⟨_,⟨_,e.1.listen.mpr b,_,_,y,a,rfl⟩,v,congrArg Prod.fst (e.branch P z),?_,?_⟩ <;>
    simp only [e.branch,e.2.2.1,e.2.2.2]

end Rule30.Two.Six.Valve.Mux
