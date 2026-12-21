import Rule30.BobbinLogicTailPrimeEpochForkTrace

/-!
One instruction first applies the requested unary operation to the
live selector. The following command history presents the phase
table to this new selector while its eastern neighbors are free.
A common duration of 168 ticks includes two further full periods.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


namespace Script
open Rule30.Commands (Op)

structure Instruction where
  update : Gate.Function
  write : Gate.Function

def code (f : Bool → Bool) : Op := (!f true,f false==f true)
def lead (f : Bool → Bool) := [code f,code id,code id,code id,code id,code id]
def image (a b : Bool) : Row := fun j =>
  if j< -180 then stock j else (table a b).testBit (j+180).toNat
def mix (x : Row) (a b : Bool) : Row := fun j => if j≤64 then image a b j else x j
def drive (a b : Bool) := history (image a b) 162
def packet (i : Instruction) (u : Bool) :=
  lead (i.update u) ++ drive (i.write u false) (i.write u true)

variable {x : Row} {a b u : Bool} {f : Bool → Bool} {i : Instruction}

theorem packet.length (i : Instruction) (u : Bool) : (packet i u).length=168 := by
  rw [packet,List.length_append,drive,history.length]
  rfl

theorem start (h : pair x=code f) : ray x 1 65=f (x 65) := by
  have p : x 63= !f true := congrArg Prod.fst h
  have q : x 64=(f false==f true) := congrArg Prod.snd h
  rw [Carrier.advance,Transit.Wake.start,show (65:Int)-2=63 by decide,
    show (65:Int)-1=64 by decide,p,q]
  cases e : x 65 <;> cases f false <;> cases f true <;> rfl

theorem enter (h : Active x (lead f)) : ray x 6 65=f (x 65) := by
  simp only [lead,Active] at h
  obtain ⟨a,b,c,d,e,g,_⟩ := h
  have m := start a
  have u := start b
  have v := start c
  have w := start d
  have q := start e
  have r := start g
  simp only [id_eq,←Carrier.add] at u v w q r
  exact r.trans (q.trans (w.trans (v.trans (u.trans m))))

theorem prepared (x : Row) (a b : Bool) : Program (mix x a b) a b (x 65) := by
  constructor
  · intro i l
    rw [Transit.West.shift,mix,if_pos (by omega),image,if_pos (by omega)]
    unfold stock wind
    rw [show (i+-180)%36=i%36 by omega]
  intro j l
  rw [Transit.West.shift,mix]
  by_cases q : j=245
  · subst j
    rw [if_neg (by decide),show (↑(245:Nat)+-180:Int)=65 by omega]
    cases a <;> cases b <;> cases x 65 <;> decide
  rw [if_pos (by omega),image,if_neg (by omega),show (↑j+-180+180:Int).toNat=j by omega,
    load,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (show ¬j≥245 by omega),
    Bool.false_and,Bool.or_false]

theorem stream (h : Active x (drive a b)) (t : Nat) (l : t≤162) :
    Equal (ray x t) (ray (mix x a b) t) := by
  have e : Equal x (mix x a b) := fun j u => (if_neg (by omega)).symm
  have g : Agree 64 (mix x a b) (image a b) := fun _ u => if_pos u
  exact e.follow h (history.active g _) (by rw [drive,history.length];exact l)

theorem packet.step (h : Active x (packet i u)) :
    ray x 6 65=i.update u (x 65) ∧
    Active (ray x 6) (drive (i.write u false) (i.write u true)) :=
  ⟨enter (Active.split h).1,(Active.split h).2⟩

end Script
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
