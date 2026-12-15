import Rule30.Quad.GliderFetchSensor

/-! Physical independence. The read address is encoded above a
horizontal cut, the records below. Within the table an entire page
depends on its own four bits and its index alone. -/
namespace Rule30.Quad.Glider.Fetch
open Branch (Block)
open Lamp.Block (prefixOp suffixOp)
open Tally (program)
open Threshold (source edge)

def cut (n : Nat) := edge (width n)+232208*↑(n+1:Nat)
def pageBase (n e : Nat) := edge (width n)+232208*↑e

private def index (n : Nat) (k : Int) := ((-1-(k-source (width n))).toNat/2524)/2

private theorem localBit (w v : Block) (m p : Memory)
    (e : w.length=v.length) (k : Int)
    (g : program (code w m) (index w.length k)=program (code v p) (index w.length k)) :
    input w m k=input v p k := by
  unfold input Threshold.seed Courier.paste Threshold.top Tally.seed Tally.road Tally.deck
  rw [(totals w m).1,(totals v p).1,←e]
  dsimp only
  unfold index at g
  rw [g]

theorem sameProgram (w : Block) (m p : Memory) (k : Int) (h : cut w.length≤k) :
    input w m k=input w p k := by
  apply localBit _ _ _ _ rfl
  have a : index w.length k<(start w).length := by
    have b := Threshold.endSlot (width w.length)
    rw [(initial w).1]
    unfold cut at h
    unfold index
    unfold width at *
    omega
  unfold code
  rw [prefixOp _ _ _ a,prefixOp _ _ _ a]

theorem sameTable (w v : Block) (m : Memory) (e : w.length=v.length)
    (k : Int) (h : k<cut w.length) : input w m k=input v m k := by
  apply localBit _ _ _ _ e
  have a : (start w).length≤index w.length k := by
    have b := Threshold.endSlot (width w.length)
    rw [(initial w).1]
    unfold cut at h
    unfold index
    unfold width at *
    omega
  have b : (start v).length=(start w).length := by rw [(initial _).1,(initial _).1,e]
  have g : (start v).length≤index w.length k := by omega
  simp only [code,suffixOp _ _ _ a,suffixOp _ _ _ g,b,←e]

private theorem pageOp (w : Block) (m : Memory) (e i : Nat) (h : e≤w.length)
    (l : width w.length-46*(e+1)≤i) (u : i<width w.length-46*e) :
    program (code w m) i=program (page (m e)) (i-(width w.length-46*(e+1))) := by
  obtain ⟨v,r,b,_⟩ := bank_split m (w.length+1) e (by omega)
  have a : (start w++v).length=width w.length-46*(e+1) := by
    rw [List.length_append,(initial _).1,b]
    unfold width;omega
  have g : i-(start w++v).length<(page (m e)).length := by
    rw [a,show (page (m e)).length=46 by rfl];omega
  rw [code,r,←List.append_assoc,←List.append_assoc,List.append_assoc (start w++v),
    suffixOp _ _ _ (by omega),dif_pos (by simp only [List.length_append] at g ⊢;omega),
    List.getElem_append_left g,program,dif_pos (by rwa [←a])]
  simp only [a]

theorem sameRecord (w v : Block) (m p : Memory) (e : Nat)
    (z : w.length=v.length) (g : m e=p e) (h : e≤w.length)
    (k : Int) (l : pageBase w.length e≤k) (u : k<pageBase w.length (e+1)) :
    input w m k=input v p k := by
  apply localBit _ _ _ _ z
  have span : width w.length-46*(e+1)≤index w.length k ∧ index w.length k<width w.length-46*e := by
    have b := Threshold.endSlot (width w.length)
    unfold pageBase at l u
    unfold index
    unfold width at *
    omega
  rw [pageOp _ m _ _ h span.1 span.2,
    pageOp _ p e _ (by omega) (by rw [←z];exact span.1) (by rw [←z];exact span.2),
    g,←z]

theorem onlyPage (w : Block) (m p : Memory) (e : Nat) (eq : ∀ i,i≠e → m i=p i)
    (k : Int) (h : k<pageBase w.length e ∨ pageBase w.length (e+1)≤k) :
    input w m k=input w p k := by
  by_cases upper : cut w.length≤k
  · exact sameProgram w m p k upper
  by_cases lower : k<edge (width w.length)
  · rw [input,input,Threshold.seed,Threshold.seed,Courier.paste,Courier.paste,
      (totals w m).1,(totals w p).1,if_pos lower,if_pos lower]
  let i := (k-edge (width w.length)).toNat/232208
  unfold cut at upper
  unfold pageBase at h
  apply sameRecord w w m p i rfl
  · exact eq _ (by unfold i;omega)
  · unfold i;omega
  · unfold pageBase i;omega
  unfold pageBase i;omega

end Rule30.Quad.Glider.Fetch
