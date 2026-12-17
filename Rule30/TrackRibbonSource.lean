import Rule30.TrackRibbonColumns

/-! The complete streams for epochs four, five and six on every
input of length 4m+1. Slots arrive in time order. No claim of a
simultaneous spatial copy of the three tapes is used here. -/
namespace Rule30.TrackRibbon
open Watched.Control.Seven.Edge.Sound
open RelayGate
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def source (w : Word) := TrackKiln.source program w
def sourceTapes (w : Word) : Triple :=
  ((Code.epoch (source w) 4).tape,(Code.epoch (source w) 5).tape,(Code.epoch (source w) 6).tape)

theorem indices (gs : List Group) (b : Bool) (i : Nat) :
    (gs.map useful)[i]?=(input gs b)[4*i+2]? := by
  induction gs generalizing i with
  | nil => simp [input]
  | cons g gs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.map_cons,List.getElem?_cons_succ,ih,
        show 4*(i+1)+2=4*i+2+1+1+1+1 by omega]
      rfl

theorem substitute (gs : List Group) (b : Bool) :
    (Track.machine program).state (false,input gs b) 2=(false,burst gs) := by
  obtain ⟨u,h,_,e⟩ := Track.residue program (input gs b) 0 gs.length (by rw [size];simp)
  have q : u=gs.map useful := by
    apply List.ext_getElem?
    intro i
    rw [e,indices gs b];simp
  rw [q] at h
  exact h

theorem expanded (gs : List Group) (b : Bool) :
    Code.epoch (source (input gs b)) 4=
      Weave.start (Track.machine program).compile (false,burst gs) := by
  rw [source,TrackBrake.canonical,show 4=2*2 by decide,Weave.at_round,
    Weave.Machine.simulated,substitute]

theorem actual (gs : List Group) (b : Bool) : sourceTapes (input gs b)=report (burst gs) false := by
  have k : (Code.epoch (source (input gs b)) 5).tape=TrackKiln.ledger (burst gs) := by
    rw [Code.epoch,expanded,Weave.first]
    exact TrackKiln.middle _ _
  have t : (Code.epoch (source (input gs b)) 6).tape=Weave.input (Track.thin (burst gs)) := by
    rw [Code.epoch,Code.epoch,expanded,Weave.first,Weave.second]
    change (Weave.start _ (Weave.turn (Track.machine program).compile (false,burst gs))).tape=_
    rw [Weave.Machine.exactly,Track.halve]
    rfl
  rw [sourceTapes,expanded,k,t,report,even]
  rfl

theorem all (w : Word) (m : Nat) (l : w.length=4*m+1) :
    data (install w) (2*w.length) 0 w.length=w ∧
    collect (install w) 0 (2*w.length) 0 m=sourceTapes w := by
  obtain ⟨gs,b,rfl,rfl⟩ := decompose m w l
  rw [size,show 2*(4*gs.length+1)=8*gs.length+2 by omega,actual]
  exact ⟨(ready gs b).inlet gs,(ready gs b).all gs⟩

def odd (w : Word) := decide (w.length%2=1)

theorem phase (gs : List Group) : Fold.parity (gs.flatMap block)=odd (burst gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons,Fold.join,block_phase,ih,
      show burst (g::gs)=Track.emit program (useful g) ++ burst gs from rfl]
    cases useful g
    · simp only [odd,Track.emit,Bool.false_eq_true,↓reduceIte,List.length_append,
        List.length_cons,List.length_nil,Bool.not_false,Bool.true_xor]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      omega
    simp only [odd,Track.emit,↓reduceIte,List.length_append,program,List.length_cons,
      List.length_nil,Bool.not_true,Bool.false_xor]
    congr 2;omega

theorem so_far (u v : List Group) (b : Bool) :
    Posted (install (input (u++v) b)) (8*(u++v).length+2) (8*u.length) (feed v b) (odd (burst u)) := by
  have w := ready (u++v) b
  have d : feed (u++v) b=u.flatMap block ++ feed v b := by
    simp [feed,List.flatMap_append]
  rw [d] at w
  have h := width u b
  simp only [feed,List.length_append,List.length_cons,List.length_nil] at h
  have q := w.skip
  rw [phase,Nat.zero_add,show (u.flatMap block).length=8*u.length by omega,Bool.false_xor] at q
  exact q

theorem transfers (u v : List Group) (g : Group) (b : Bool) :
    let x := install (input (u++g::v) b)
    let n := 8*(u++g::v).length+2
    let i := 8*u.length+4
    let t := Fold.letter i
    let z := Fold.address n i
    (run x t (z+5),run x (t+2) (z+2),run x (t+3) (z+2),run x (t+3) z,run x (t+6) (z+1))=
      (odd (burst u),useful g,!useful g && !odd (burst u),useful g,odd (burst (u++[g]))) := by
  have p : Posted (install (input (u++g::v) b)) (8*(u++g::v).length+2) (8*u.length)
      (block g ++ feed v b) (odd (burst u)) := so_far u (g::v) b
  have q := p.group.1
  have f : odd (burst (u++[g]))=(!(odd (burst u) ^^ useful g)) := by
    rw [←phase,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Fold.join,phase,block_phase]
    cases odd (burst u) <;> cases useful g <;> rfl
  rw [sample,shown,raw,raw,raw,raw,raw,raw,raw] at q
  simp only [Prod.mk.injEq] at q
  dsimp only
  rw [f]
  simp only [show ∀z : Int,z+1+1=z+2 by intro;omega,show ∀z : Int,z+1+(-1)=z by intro;omega,
    Int.add_zero] at q
  obtain ⟨_,k,_,_,_,c,d,e,h⟩ := q
  unfold focus at k
  rw [show ∀z : Int,4- -(z+1)=z+5 by intro;omega] at k
  rw [k,c,d,e,h]

theorem report_phase (gs : List Group) (b : Bool) :
    Shell.At (install (input gs b)) (Fold.endAt (8*gs.length+2)) 0 (!odd (burst gs)) := by
  have u := so_far gs [] b
  rw [List.append_nil] at u
  have h := u.endAt (by rw [show feed [] b=[b,b] from rfl];simp)
  rw [show Fold.parity (feed [] b)=false by cases b <;> rfl,Bool.xor_false] at h
  exact h

end Rule30.TrackRibbon
