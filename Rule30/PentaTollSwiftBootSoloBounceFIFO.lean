import Rule30.PentaTollSwiftBootSoloBounce

/-! Ordered pickup test for the three-contact receiver. The two
steps of a zero branch suffice to re-encode the full pending
word even though its second unary field has not yet been read. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce
open FIFO (segment)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

def pending (x : Trace) (j : Nat) (seed : List Bool) : Nat → List Bool
  | 0 => seed
  | n+1 => (pending x j seed n).tail ++ send x (j+n)

def Valid (x : Trace) (j : Nat) (seed : List Bool) (n : Nat) :=
  ∀r,r<n → (pending x j seed r).head?=some (x.pickup (j+r))

def Infinite (x : Trace) (b : Nat) := ∀n,Valid x 0 (Transfer.word 0 b) n

theorem compose (x : Trace) (j : Nat) (seed : List Bool) (m n : Nat) :
    pending x j seed (m+n)=pending x (j+m) (pending x j seed m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show m+(n+1)=m+n+1 by omega,pending,ih,pending,Nat.add_assoc]

theorem split (x : Trace) (j : Nat) (seed : List Bool) (m n : Nat) :
    Valid x j seed (m+n) ↔ Valid x j seed m ∧ Valid x (j+m) (pending x j seed m) n := by
  constructor
  · intro v
    refine ⟨fun i l=>v i (by omega),?_⟩
    intro i l
    rw [←compose,Nat.add_assoc]
    exact v _ (by omega)
  rintro ⟨s,t⟩ i l
  by_cases h : i<m
  · exact s i h
  have f := t (i-m) (by omega)
  rw [←compose,Nat.add_assoc,show m+(i-m)=i by omega] at f
  exact f

theorem block (x : Trace) (j : Nat) (w rest : List Bool)
    (v : Valid x j (w++rest) w.length) :
    segment (x.pickup) j w.length=w ∧ pending x j (w++rest) w.length=rest++pulses x j w.length := by
  induction w generalizing j rest with
  | nil => simp [segment,pending,pulses]
  | cons a w ih =>
    rw [List.length_cons,show w.length+1=1+w.length by omega,split] at v
    have b : x.pickup j=a := (Option.some.inj (v.1 0 (by decide))).symm
    have e : pending x j ((a::w)++rest) 1=w++(rest++send x j) := by
      rw [pending,pending,List.cons_append,List.tail_cons,List.append_assoc,Nat.add_zero]
    have t := v.2
    rw [e] at t
    obtain ⟨s,p⟩ := ih _ _ t
    rw [List.length_cons,segment,b,s,pulses,show w.length+1=1+w.length by omega,
      compose,e,p,List.append_assoc]
    exact ⟨rfl,rfl⟩

variable {x : Trace} {j a b : Nat}

theorem parse (a b : Nat)
    (h : segment (x.pickup) j (Transfer.width a b)=Transfer.word a b) :
    Starts x j a ∧ x.pickup (j+(a+1))=false ∧ Starts x (j+(a+2)) (b+1) := by
  rw [show Transfer.width a b=(a+1)+(b+1+1+1) by unfold Transfer.width;omega,FIFO.merge,
    show segment (x.pickup) (j+(a+1)) (b+1+1+1)=x.pickup (j+(a+1))::
      segment (x.pickup) (j+(a+1)+1) (b+1+1) from rfl,Transfer.word,
    show j+(a+1)+1=j+(a+2) by omega] at h
  have v := FIFO.count (x.pickup) j (a+1)
  have e : (Down.word a).length=a+1 := by simp [Down.word]
  obtain ⟨r,t⟩ := List.append_inj h (v.trans e.symm)
  exact ⟨r,List.cons.inj t⟩

theorem transfer (h : Live x) (q : phase x j=false)
    (v : Valid x j (Transfer.word (a+1) b) (Transfer.width (a+1) b)) :
    phase x (j+Transfer.width (a+1) b)=false ∧
      pending x j (Transfer.word (a+1) b) (Transfer.width (a+1) b)=Transfer.word a (b+1) ∧
      ∀i,i<Transfer.width (a+1) b → alarm x (j+i)=false := by
  have r := block x j (Transfer.word (a+1) b) []
  rw [List.append_nil,Transfer.size,List.nil_append] at r
  obtain ⟨terms,p⟩ := r v
  have g := parse _ _ terms
  obtain ⟨u,w,s⟩ := drop h g.1 q
  have e : phase x (j+(a+1+2))=true := by
    rw [show j+(a+1+2)=j+(a+2)+1 by omega,next,w];rfl
  obtain ⟨f,d,t⟩ := fill h g.2.2 e
  refine ⟨?_,?_,?_⟩
  · rw [show j+Transfer.width (a+1) b=j+(a+1+2)+(b+1+1) by unfold Transfer.width;omega]
    exact d
  · rw [p,show Transfer.width (a+1) b=(a+2)+(b+1+1+1) by unfold Transfer.width;omega,append,u,pulses,
      h.output,g.2.1,w,show j+(a+2)+1=j+(a+1+2) by omega,f,Transfer.word,Down.cons]
    rfl
  intro i l
  unfold Transfer.width at l
  unfold alarm
  by_cases z : i≤a+1
  · rw [s i z];rfl
  by_cases z : i=a+2
  · have b := ((more _ _ _).mp g.2.2).1
    rw [show j+i+1=j+(a+1+2) by omega,(h _).1,b,Bool.not_true,Bool.and_false]
  rw [show j+i=j+(a+1+2)+(i-(a+1+2)) by omega,t _ (by omega)]
  rfl

theorem reverse (h : Live x) (q : phase x j=false) (v : Valid x j (Transfer.word 0 b) 2) :
    phase x (j+2)=false ∧ pending x j (Transfer.word 0 b) 2=Transfer.word (b+1) 0 ∧
      alarm x j=true ∧ alarm x (j+1)=false := by
  have u : x.pickup j=false := (Option.some.inj (v 0 (by decide))).symm
  have z : x.pickup (j+1)=false := (Option.some.inj (v 1 (by decide))).symm
  have t : phase x (j+1)=true := by rw [next,q];rfl
  refine ⟨?_,?_,?_,?_⟩
  · rw [next,t,z];rfl
  · rw [pending,pending,pending,Nat.add_zero,h.output,h.output,q,t,u,z]
    simp [Transfer.word,Down.word]
  · rw [alarm,(h j).2.2,(h _).1,q,u,z];rfl
  rw [alarm,(h (j+1)).2.2,t];rfl

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce
