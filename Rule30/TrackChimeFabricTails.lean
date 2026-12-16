import Rule30.TrackChimeFabricProduct

/-! Initialization of the product is a finite word between two
fixed periodic backgrounds. The only distinguished column is
the first blank beyond the literal data. No delayed result appears
in this seed. -/
namespace Rule30.TrackChime.Fabric
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word cursor)
set_option Elab.async false
set_option maxHeartbeats 400000

variable (p : CTS.Program) (w : Word)

def west (x : Int) : Cell p :=
  ⟨Flare.bit (18+x),.stock (.inr (fresh p)),false⟩

def east : Cell p := ⟨false,.sea,false⟩

def marker : Cell p :=
  ⟨false,.working (place true (Sieve.residue (Sieve.rim p w)) ⟨false,false,true,0,false⟩
      (format p w 0) (true,cursor p 0)),false⟩

theorem periodic (x : Int) : west p (x+143)=west p x := by
  unfold west
  rw [Flare.same (i:=18+(x+143)) (j:=18+x) (by omega)]

theorem width : Sieve.rim p w=Sieve.rim p []+w.length := by
  simp only [Sieve.rim,(TrackOrigin.compact p w).2.2,(TrackOrigin.compact p []).2.2,
    List.length_append,List.length_nil,List.length_cons]
  omega

theorem clear (x : Int) : (seed p w x).back=false := by
  by_cases l : x<root p w
  · rw [seed,left p w 0 x l]
    rfl
  by_cases r : root p w<x
  · rw [seed,right p w 0 x (by omega)]
    rfl
  rw [seed,gateAt p w 0 x 0 0 (by omega) rfl]
  change sound p w 0 0=false
  rw [sound,if_pos (by unfold Divider.origin Sieve.base;omega)]

theorem reference : seed p w (root p w)=marker p w := by
  have b : Cone.row p w (root p w)=false := Sieve.blank p w _ (Int.le_refl _)
  have e := operates p w 0 0
  rw [firstRay,worldInput,Sieve.lamp,Sieve.reference,run] at e
  change place true (Sieve.residue (Sieve.rim p w))
    ⟨Cone.row p w (root p w),false,true,0,Cone.row p w (root p w)⟩ _ _=_ at e
  rw [b] at e
  have y : seed p w (root p w)=
      ⟨Cone.row p w (root p w),layer p w 0 (root p w),(seed p w (root p w)).back⟩ := rfl
  rw [y,b,clear,gateAt p w 0 _ 0 0 (by omega) rfl,marker,e]

theorem westOf (x : Int) (l : x≤ -7) : seed p w x=west p x := by
  have a : x<root p w := by unfold root;omega
  have v : ¬(root p w-x).toNat+0<Divider.origin p w := by
    unfold Divider.origin Sieve.base root
    omega
  rw [seed,left _ _ _ _ a,format,if_neg v,Cone.row,Short.install,if_pos (by omega)]
  rfl

theorem eastOf (x : Int) (r : root p w<x) : seed p w x=east p := by
  rw [seed,right p w 0 x (by omega),Sieve.blank _ _ _ (Int.le_of_lt r)]
  rfl

/-- Finite data word starts at -6 and includes the marker. -/
def central : List (Cell p) :=
  List.ofFn fun j : Fin (Sieve.rim p w+7) => seed p w (↑j.val-6)

theorem literal (x : Int) :
    seed p w x=
      if x≤ -7 then west p x
      else if root p w<x then east p
      else (central p w)[(x+6).toNat]?.getD (east p) := by
  split
  · exact westOf _ _ _ (by omega)
  split
  · exact eastOf _ _ _ (by omega)
  have h : (x+6).toNat<Sieve.rim p w+7 := by unfold root at *;omega
  have b : (x+6).toNat < (central p w).length := by rw [central,List.length_ofFn];exact h
  rw [List.getElem?_eq_getElem b]
  simp only [central,List.getElem_ofFn,
    Option.getD_some,show ↑(x+6).toNat-6=x by omega]

end Rule30.TrackChime.Fabric
