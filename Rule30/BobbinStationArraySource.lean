import Rule30.BobbinStationArrayRepeat

/-!
The original five-rule cyclic tag system on a circuit of NANDs.
First form the complement of the two-input conjunction. Each new
input costs three NANDs. The last NAND recovers the positive output.
The circuit and its width depend on the input length alone.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Array.Source
open ForwardLoom.Bobbin
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Action (Gate nand result)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

def gates (z i : Nat) : Nat → List Gate
  | 0 => [nand z z]
  | n+1 => nand i i::nand z (z+1)::nand (z+2) (z+2)::gates (z+3) (i+1) n

def circuit (n : Nat) := nand 0 1::gates (2+n) 2 n
def tape (s : Word) (p q : Bool) := Exact.install Exact.verdict (p::q::s) (circuit s.length)
def answer (s : Word) (p q : Bool) := (p && q) || s.contains true

private theorem one (u : Word) (g : Gate) (gs : List Gate) :
    Exact.outcome u (g::gs)=Exact.outcome (u++[g u]) gs := by
  rw [Exact.outcome,Exact.outcome,Action.result,Action.result,Action.answers,List.append_assoc]
  rfl

private theorem applyGates (s : Word) (u : Word) (z i : Nat) (r : Bool)
    (len : u.length=z+1) (lt : i+s.length≤z)
    (bits : ∀ j<s.length, u[i+j]?=s[j]?) (prev : u[z]?=some (!r)) :
    Exact.outcome u (gates z i s.length)=(r || s.contains true) := by
  induction s generalizing u z i r with
  | nil =>
    rw [List.length_nil,gates,show [nand z z]=[]++[nand z z] from rfl,Exact.lastGate,
      Action.result,Action.answers,List.append_nil,nand,prev]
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
    rw [List.length_cons,gates,one,a,one,b,one,c]
    have e : (r || (d::s).contains true)=((r || d) || s.contains true) := by
      cases d <;> cases r <;> simp
    rw [e]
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

theorem computes : Exact.outcome (p::q::s) (circuit s.length)=answer s p q := by
  rw [circuit,one,answer]
  have b : nand 0 1 (p::q::s)=(!(p && q)) := rfl
  rw [b]
  apply applyGates
  · simp;omega
  · omega
  · intro j hj
    rw [List.getElem?_append_left (by simp;omega),show 2+j=j+1+1 by omega]
    rfl
  rw [show 2+s.length=(p::q::s).length by simp;omega]
  simp

theorem width (t : Word) (a b : Bool) (eq : s.length=t.length) :
    (tape s p q).length=(tape t a b).length :=
  Exact.sameWidth _ _ _ _ _ (by simp [eq]) (by rw [eq])

theorem exhausts :
    (∃ t,line ForwardLoom.Bobbin.source (tape s p q) t=[]) ↔ answer s p q=true := by
  rw [tape,Exact.decision,computes]

theorem hitIff : (∃ t,hit s p q t) ↔ answer s p q=true := by
  rw [answer,Bool.or_eq_true,List.contains_iff_mem,List.mem_iff_getElem?]
  constructor
  · rintro ⟨t,(_|_)⟩
    · rename_i e
      exact Or.inl e.2
    rename_i e
    obtain ⟨i,h,_⟩ := e
    exact Or.inr ⟨i,h⟩
  rintro (e|⟨i,h⟩)
  · exact ⟨6256,Or.inl ⟨rfl,e⟩⟩
  exact ⟨read i,Or.inr ⟨i,h,rfl⟩⟩

theorem physical (m n : Nat) (bound : depth s≤m) :
    (∃ t,line ForwardLoom.Bobbin.source (tape s p q) t=[]) ↔
      detector.eventually (input m n s p q) := by
  rw [exhausts,←hitIff]
  constructor
  · rintro ⟨t,h⟩
    refine ⟨Flight.span m n+t,(stationary m n s p q bound _).mpr ⟨by omega,?_⟩⟩
    rw [Nat.add_sub_cancel_left]
    exact h
  rintro ⟨t,h⟩
  exact ⟨_,((stationary m n s p q bound t).mp h).2⟩

end Rule30.Quad.Command.BobbinStation.Bank.Array.Source
