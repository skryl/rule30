import Rule30.BobbinStationFoldLoop

/-!
Every NAND output of the original five-rule FIFO, including the two
complement operations per input. The detector reports on precisely
the members whose finite FIFO empties.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Fold.Source
open Array.Source (exhausts)
open Array (read store moment)
open ForwardLoom.Bobbin
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Action (Gate nand result)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

def stages (b : Bool) : Word → Word
  | [] => [b]
  | d::s => (!d)::(b || d)::(!(b || d))::stages (b || d) s

private theorem applyGates (s : Word) (u : Word) (z i : Nat) (r : Bool)
    (len : u.length=z+1) (lt : i+s.length≤z)
    (bits : ∀ j<s.length, u[i+j]?=s[j]?) (prev : u[z]?=some (!r)) :
    Action.answers u (Array.Source.gates z i s.length)=stages r s := by
  induction s generalizing u z i r with
  | nil =>
    rw [List.length_nil,Array.Source.gates,Action.answers,nand,prev]
    cases r <;> rfl
  | cons d s ih =>
    rw [List.length_cons] at lt
    have xd : u[i]?=some d := bits 0 (by simp)
    have a : nand i i u=(!d) := by rw [nand,xd];cases d <;> rfl
    let v := u++[!d]
    have vl : v.length=z+2 := by simp [v,len]
    have b : nand z (z+1) v=(r || d) := by
      rw [nand,show v[z]?=u[z]? by exact List.getElem?_append_left (by omega),
        prev,show v[z+1]?=some (!d) by
          rw [show z+1=u.length by omega];simp [v]]
      cases d <;> cases r <;> rfl
    let w := v++[r || d]
    have wl : w.length=z+3 := by simp [w,vl]
    have c : nand (z+2) (z+2) w=(!(r || d)) := by
      rw [nand,show w[z+2]?=some (r || d) by
        rw [show z+2=v.length by omega];simp [w]]
      cases d <;> cases r <;> rfl
    rw [List.length_cons,Array.Source.gates,Action.answers,a,Action.answers,b,Action.answers,c,stages]
    congr 1
    congr 1
    congr 1
    apply ih (w++[!(r || d)]) (z+3) (i+1) (r || d)
    · simp [wl]
    · omega
    · intro j hj
      have h := bits (j+1) (by simp [hj])
      rw [show i+(j+1)=i+1+j by omega,List.getElem?_cons_succ] at h
      rw [List.getElem?_append_left (by omega)]
      unfold w v
      rw [List.getElem?_append_left (by simp [len];omega),List.getElem?_append_left (by omega),h]
    rw [show z+3=w.length by omega]
    simp

variable (s : Word) (p q : Bool)

theorem complete : Action.answers (p::q::s) (Array.Source.circuit s.length)=
    Pair.nand p q::stages (p && q) s := by
  rw [Array.Source.circuit,Action.answers]
  have b : nand 0 1 (p::q::s)=(!(p && q)) := rfl
  rw [b]
  congr 1
  apply applyGates
  · simp;omega
  · omega
  · intro j hj
    rw [List.getElem?_append_left (by simp;omega),show 2+j=j+1+1 by omega]
    rfl
  rw [show 2+s.length=(p::q::s).length by simp;omega]
  simp

theorem hitIff : (∃ t,hit s p q t) ↔ Array.Source.answer s p q=true := by
  rw [Array.Source.answer,Bool.or_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨t,(⟨_,z⟩|⟨_,i,lt,_,z⟩)⟩
    · exact Or.inl z
    have ok : (state (p && q) (s.take i) || s[i])=true := by
      rcases z with ⟨_,_,f⟩|⟨_,_,f⟩
      · simp only [Bool.false_or] at f
        simp [f]
      exact f
    rw [state,Bool.or_eq_true,Bool.or_eq_true,List.contains_iff_mem] at ok
    rcases ok with (z|z)|z
    · exact Or.inl z
    · exact Or.inr (List.mem_of_mem_take z)
    · exact Or.inr (z ▸ List.getElem_mem lt)
  rintro (z|z)
  · exact ⟨6256,Or.inl ⟨rfl,z⟩⟩
  obtain ⟨i,lt,e⟩ := List.mem_iff_getElem.mp z
  exact ⟨read i+816,Or.inr ⟨by unfold Array.read;omega,i,lt,by unfold Array.read;omega,
    Or.inr ⟨by unfold Array.read;omega,rfl,by simp [e]⟩⟩⟩

theorem physical (m n : Nat) (bound : Array.depth s≤m) :
    (∃ t,line ForwardLoom.Bobbin.source (Array.Source.tape s p q) t=[]) ↔
      detector.eventually (input m n s p q) := by
  rw [exhausts,←hitIff]
  constructor
  · rintro ⟨t,h⟩
    refine ⟨Flight.span m n+t,(stationary m n s p q bound _).mpr ⟨by omega,?_⟩⟩
    rw [Nat.add_sub_cancel_left]
    exact h
  rintro ⟨t,h⟩
  exact ⟨_,((stationary m n s p q bound t).mp h).2⟩

end Rule30.Quad.Command.BobbinStation.Bank.Fold.Source
