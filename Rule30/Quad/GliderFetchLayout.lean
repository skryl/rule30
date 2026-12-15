import Rule30.Quad.GliderFetchCode

/-! Program and memory have disjoint input regions. Each of the four
operands is present literally at a known site in the initial row. -/
namespace Rule30.Quad.Glider.Fetch
open Ruler Packet
open Branch (Block)
open Lamp.Block (total plus many)
open Tally (program count deck)
open Threshold (pause)
open List (replicate)

structure Position (p : Block) (i : Nat) (r : Record) : Prop where
  room : 6≤i ∧ i+23≤p.length
  trail : ∀ k,i-6≤k → k<i → program p k=pause
  head : program p i=.sense r.a r.b
  next : program p (i+1)=.test r.c r.d

theorem located (w : Block) (m : Memory) (e : Nat) (g : e≤w.length) :
    Position (code w m) (slot w.length e) (m e) ∧
    count (program (code w m)) (slot w.length e)=1184*total w-594 := by
  obtain ⟨u,eq,size,z⟩ := bank_split m (w.length+1) e (by omega)
  let a := start w ++ u
  let b := a ++ replicate 23 pause
  let v := task (m e) ++ replicate 18 pause ++ bank m e
  have parts : code w m=b++v := by
    unfold code b a v
    rw [eq,page];simp only [List.append_assoc]
  have widthEq : slot w.length e=b.length := by
    unfold b a slot width
    rw [List.length_append,List.length_append,(initial w).1,size,List.length_replicate]
    omega
  constructor
  · refine ⟨?_,?_,?_,?_⟩
    · rw [(totals _ _).1];unfold slot width;omega
    · intro k l h
      rw [parts,Lamp.Block.prefixOp _ _ _ (by omega),show b=a++replicate 23 pause by rfl,
        Lamp.Block.suffixOp _ _ _ (by have : b.length=a.length+23 := (by simp [b]);omega)]
      have y : b.length=a.length+23 := by simp [b]
      rw [dif_pos (by rw [List.length_replicate];omega),List.getElem_replicate]
    · rw [parts,widthEq,Lamp.Block.suffixOp _ _ _ (Nat.le_refl _),Nat.sub_self,
        dif_pos (by simp [v,task])]
      rfl
    rw [parts,widthEq,Lamp.Block.suffixOp _ _ _ (by omega),show b.length+1-b.length=1 by omega,
      dif_pos (by simp [v,task])]
    rfl
  rw [parts,widthEq,Lamp.Block.prefixSum _ _ _ (Nat.le_refl _)]
  change total b=_
  unfold b a
  rw [plus,plus,z,(initial _).2,many]
  simp [pause,Tally.Op.change]

def address (n e : Nat) := Threshold.source (width n)-5048*↑(slot n e)

private theorem pair {p : Block} {i : Nat} {a b : Bool}
    (le : i<p.length) (eq : (program p i).first=.probe a b) :
    let j := Threshold.source p.length-5048*↑i
    Threshold.seed p (j-1379)=a ∧ Threshold.seed p (j-1380)=b := by
  let j := Threshold.source p.length-5048*↑i
  have m : Tally.Bank (Threshold.top p) j (Tally.phase false) (deck (Tally.tail (program p) i)) :=
    (Threshold.machine p).bank.skipOp i
  have z := m.first
  rw [show deck (Tally.tail (program p) i) 0=.probe a b by
      change (program p (i+0)).first=_
      exact eq] at z
  have g := z.pair
  have h (k : Int) (u : j-5048≤k) : Threshold.seed p k=Threshold.top p k :=
    by simpa only [origin] using Threshold.high p 0 k (by have := Threshold.endSlot p.length;unfold j at u;omega)
  change Threshold.seed p (j-1379)=a ∧ Threshold.seed p (j-1380)=b
  rw [h _ (by omega),h _ (by omega)]
  rw [show j-2524+1145=j-1379 by omega,show j-2524+1144=j-1380 by omega] at g
  simpa using g

theorem literal (w : Block) (m : Memory) (e : Nat) (g : e≤w.length) :
    let j := address w.length e
    let x := input w m
    x (j-1379)=(m e).a ∧ x (j-1380)=(m e).b ∧ x (j-6427)=(m e).c ∧ x (j-6428)=(m e).d := by
  have a := (located w m e g).1
  have h := a.room
  have p := pair (p:=code w m) (i:=slot w.length e) (a:=(m e).a) (b:=(m e).b)
    (by omega) (by rw [a.head];rfl)
  have q := pair (p:=code w m) (i:=slot w.length e+1) (a:=(m e).c) (b:=(m e).d)
    (by omega) (by rw [a.next];rfl)
  dsimp only at p q ⊢
  rw [(totals w m).1] at p q
  rw [show Threshold.source (width w.length)-5048*↑(slot w.length e+1:Nat)-1379=
        address w.length e-6427 by unfold address;omega,
      show Threshold.source (width w.length)-5048*↑(slot w.length e+1:Nat)-1380=
        address w.length e-6428 by unfold address;omega] at q
  exact ⟨p.1,p.2,q⟩

end Rule30.Quad.Glider.Fetch
