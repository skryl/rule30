import Rule30.TrackFlagLength

/-! A single aligned marker on the literal east input. At time zero,
probing the end claimed by a candidate CM2 preparation identifies the
entire compiled input. The same probe works at each aligned return. -/
namespace Rule30.TrackFlag.Fixed
open DoubleRelay.Bobbin
open TrackBeacon (Word)
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4000

def probe (u : Word) : Int := 13245+↑(Weave.input u).length

def marked (q : Nat) (b : Bool) (u : Word) :=
  scheduled q b (Weave.input u) [false,false]

private theorem index (u : Word) (j : Nat) :
    (Weave.input u++[false,false,true])[4*j+2]?.getD false=true ↔ j=2*u.length := by
  induction u generalizing j with
  | nil =>
    cases j with
    | zero => decide
    | succ j =>
      rw [List.getElem?_eq_none (by simp [Weave.input];omega)]
      simp
  | cons x u ih =>
    rw [Weave.input,List.flatMap_cons,List.append_assoc,List.length_cons]
    cases j with
    | zero => cases x <;> simp [Weave.letter] <;> omega
    | succ j =>
      cases j with
      | zero => cases x <;> simp [Weave.letter] <;> omega
      | succ j =>
        have e : (Weave.letter x).length=8 := by cases x <;> rfl
        rw [List.getElem?_append_right (by omega),e,show 4*(j+1+1)+2-8=4*j+2 by omega]
        exact (ih j).trans (by omega)

theorem fourth (q : Nat) (b : Bool) (u : Word) (j : Nat) :
    (marked q b u).x (13245+↑(4*j:Nat))=true ↔ j=2*u.length := by
  rw [show (13245:Int)+↑(4*j:Nat)=13243+↑(4*j+2:Nat) by omega]
  rw [show (marked q b u).x=arranged q b (Weave.input u) [false,false] from rfl]
  rw [readAt,List.append_assoc]
  exact index u j

theorem aligned (q : Nat) (b : Bool) (u v : Word) :
    (marked q b u).x (probe v)=true ↔ (Weave.input v).length=(Weave.input u).length := by
  have e : probe v=13245+↑(4*(2*v.length):Nat) := by rw [probe,Weave.length];omega
  rw [e,fourth,Weave.length,Weave.length]
  omega

variable (p : Two.CM.Table) (s : Two.CM.State) (q : Nat) (b : Bool)
def installed := circuit p s q b [false,false]

theorem signature (p' : Two.CM.Table) (s' : Two.CM.State) :
    (installed p s q b).x (probe (packed p' s'))=true ↔ packed p' s'=packed p s :=
  (aligned q b (packed p s) (packed p' s')).trans (unique (p:=p') (s:=s') (p':=p) (s':=s))

end Rule30.TrackFlag.Fixed
