import Rule30.PentaTriadWings

namespace Rule30.Penta.Triad
open Rule30.Penta.Counter
open Counter.Symbol
set_option Elab.async false
set_option maxRecDepth 4096
variable {Q : Type} {p : Program Q} {i j k : Q} {q t b z : Bool} {r : Bool}
variable {s : Two.Config Q}
open Token
variable {a : Token Q} {u v w y : Word Q}

def Four (p : Program Q) (u y : Word Q) :=
  ∃a v w x, Pass p false u false v ∧
    Pass p false v a w ∧ Pass p a w a x ∧ Pass p a x false y

theorem liftTest {L K : Counter.Tape Q}
    (f : Pass p false u false (encoded L)) (g : Relay p z false z L K) :
    Four p u (encoded K) := by
  obtain ⟨w,x,a,b,c⟩ := g
  have e : (xor z false)=z ∧ (xor z z)=false := by cases z <;> exact ⟨rfl,rfl⟩
  rw [e.1,e.2] at c
  exact ⟨z,_,_,_,f,a,b,c⟩

theorem decX (h : p i=.decX j k) (m n : Nat) :
    Four p (beginAt ⟨i,m,n⟩) (beginAt ⟨Counter.next p i m,m-1,n⟩) := by
  have e : p i≠.halt := by rw [h];nofun
  have t : Testing p i false := fun _ => by rw [rule,h];rfl
  have u := checkTest t e m
  have v := bypass (i:=i) (r:=true) false (fun _ => by rw [rule,h];rfl) e n
  have f := (relayTest (p:=p) (i:=i) (r:=false) (by rw [h];rfl) m).chain
    (retain p i (Counter.zero m) (Counter.zero m) true n)
  apply liftTest _ f
  simpa only [encoded,beginAt,Counter.input,List.map_append] using u.thenDo v


theorem decY (h : p i=.decY j k) (m n : Nat) :
    Four p (beginAt ⟨i,m,n⟩) (beginAt ⟨Counter.next p i n,m,n-1⟩) := by
  have e : p i≠.halt := by rw [h];nofun
  have t : Testing p i true := fun _ => by rw [rule,h];rfl
  have u := bypass (i:=i) (r:=false) true (fun _ => by rw [rule,h];rfl) e m
  have v := checkTest t e n
  have f := (retain p i (Counter.zero n) false false m).chain
    (relayTest (p:=p) (i:=i) (r:=true) (by rw [h];rfl) n)
  apply liftTest _ f
  simpa only [encoded,beginAt,Counter.input,List.map_append] using u.thenDo v

theorem instruction (h : ¬Two.stopped p s) :
    Pass p false (beginAt s) false (beginAt (Two.step p s)) ∨
      Four p (beginAt s) (beginAt (Two.step p s)) := by
  obtain ⟨i,m,n⟩ := s
  change p i≠.halt at h
  unfold Two.step
  dsimp only
  cases e : p i with
  | halt => contradiction
  | incX j => exact .inl (incX e m n)
  | incY j => exact .inl (incY e m n)
  | decX j k =>
    right
    by_cases g : m=0 <;> simpa [Counter.next,e,dest,Counter.zero,g] using decX e m n
  | decY j k =>
    right
    by_cases g : n=0 <;> simpa [Counter.next,e,dest,Counter.zero,g] using decY e m n


end Rule30.Penta.Triad
