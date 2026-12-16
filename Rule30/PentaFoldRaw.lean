import Rule30.PentaFoldIndex

/-! The raw sender film gives all child taps at the same moving head
as the report tap. This file is an observation lemma for the proof. -/
namespace Rule30.Penta.Slant.Difference.Input.Fold
open Tern (Label Covers ticks pins)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096

variable {Q : Type} [DecidableEq Q] (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)

def ideal := Lab.clocked p S (Tern.play p S s)
def value (j w : Nat) := Tern.sample (Tern.play p S s j).2 (channel p S w)
def prefixBit (j w : Nat) :=
  if hj : j<(Tern.start s).length then
    Tern.sample (Tern.bit (Tern.start s)[j]) (channel p S w)
  else false

theorem controlAt (j w : Nat) (b : w<ticks p S) :
    Lab.controls p S (Tern.play p S s) (ticks p S*j+w)=value p S s j w := by
  have l : w<(pins p S).length := by rw [Tern.size];exact b
  rw [Lab.command _ _ _ _ _ b,Lab.words,←Tern.wiring,List.getElem?_map,value,
    channel,List.getElem?_eq_getElem l]
  rfl

theorem early (j w : Nat) (h : j<(Tern.start s).length) :
    prefixBit p S s j w=value p S s j w := by
  rw [prefixBit,dif_pos h,value,Tern.entry _ _ _ _ h]

theorem physical (j w : Nat) (b : w<ticks p S) :
    ideal p S s (39*(ticks p S*j+w)+8) (Lab.site (ticks p S*j+w))=
      (Cord.record (Tern.play p S s j).1 (Lab.words p S (Tern.play p S s) j) w).1 := by
  rw [ideal,Lab.clocked,Lab.tap,Lab.part _ _ _ _ _
    (Lab.beginning (Tern.actual _ _ _) j) (Nat.le_of_lt b),
    Lab.command _ _ _ _ _ b]
  simp only [Drum.runBits,Cord.record]

theorem delayed (h : Covers S) (k w i : Nat) (b : i<3) (a : Label Q)
    (e : channel p S w=some a) :
    Rail.read (arc p S s w i).line (ideal p S s) k=
      value p S s ((Tern.start s).length+3*k+i) w := by
  have l := Tern.portBound h p i b a
  have u : index p S w i=Tern.port p S i a := by rw [index,e]
  simp only [Rail.read,Line.send,Line.source,Line.block,arc,u]
  rw [show -18*↑(ticks p S*k+Tern.port p S i a)-1=
      Lab.site (ticks p S*k+Tern.port p S i a) by rfl,
    physical _ _ _ _ _ l,value,Tern.carry _ _ _ _ _ b,e]
  change _=((Tern.harvest p S (Cord.record (Tern.play p S s k).1
    (Lab.words p S (Tern.play p S s) k)))[i]?.getD (fun _ => false)) a
  rw [Tern.lookup _ _ _ _ b]

end Rule30.Penta.Slant.Difference.Input.Fold
