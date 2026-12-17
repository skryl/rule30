import Rule30.TrackFugueRails

/-! Reading disjoint contacts, then dropping only inactive suffixes,
gives the entire pair of CTS tapes at each generation. -/
namespace Rule30.TrackFugue
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def board (x : Row) (z : Int) (sites : Nat → List Nat) (decode : Word → Word) :=
  (List.range 8).flatMap fun i => decode (pick x z (sites i))

def sweep (x : Row) (sites : Nat → List Nat) (decode : Word → Word) (t : Nat) :
    Nat → Nat → Word
  | _,0 => []
  | i,n+1 => board x (base i t) sites decode ++ sweep x sites decode t (i+1) n

def scanX (x : Row) (t n : Nat) := sweep x Xsites keep t 0 n
def scanY (x : Row) (t n : Nat) := sweep x Ysites trim t 0 n

private theorem repeated (w : Word) (k : Nat) : turn w k=w.map (fun a => hot a k) := by
  by_cases l : k%2=0 <;> simp [turn,hot,exchange,l]

private theorem every (a : Bool) (L : Nat → Word) (f : Bool → Word)
    (h : ∀ i : Fin 8,L i.val=f ((tile a)[i.val]?.getD false)) :
    (List.range 8).flatMap L=(tile a).flatMap f := by
  have r : (List.range 8).map L=(tile a).map f := by
    apply List.ext_getElem
    · rw [List.length_map,List.length_range,List.length_map];rfl
    intro i l m
    rw [List.getElem_map,List.getElem_range,List.getElem_map]
    simp only [List.length_map,List.length_range] at l m
    simpa only [List.getElem?_eq_getElem m,Option.getD_some] using h ⟨i,l⟩
  exact congrArg List.flatten r

theorem portion (u v : Word) (k : Nat) :
    let x := install.row (letters (u++v))
    let t := clock k
    let w := letters (turn v k)
    sweep (run x t) Xsites keep t u.length v.length=Weave.input w ∧
    sweep (run x (t+145)) Ysites trim (t+145) u.length v.length=ledger w := by
  induction v generalizing u with
  | nil => rw [repeated];exact ⟨rfl,rfl⟩
  | cons a v ih =>
    have q := ih (u++[a])
    simp only [List.append_assoc,List.cons_append,List.nil_append,List.length_append,
      List.length_singleton] at q
    have p : turn (a::v) k=hot a k::turn v k := by rw [repeated,repeated,List.map_cons]
    have r : letters (turn (a::v) k)=tile (hot a k)++letters (turn v k) := by rw [p];rfl
    dsimp only
    rw [r,List.length_cons,sweep,sweep,q.1,q.2]
    simp only [Weave.input,ledger,List.flatMap_append]
    constructor
    · apply congrArg (fun z : Word => z ++ Weave.input (letters (turn v k)))
      rw [board];apply every
      intro i
      rw [show install.row (letters (u++a::v))=row u v a from rfl,X_read u v a k i]
      generalize (tile (hot a k))[i.val]?.getD false=b
      cases b <;> rfl
    apply congrArg (fun z : Word => z ++ ledger (letters (turn v k)))
    rw [board];apply every
    intro i
    rw [show install.row (letters (u++a::v))=row u v a from rfl,Y_read u v a k i]
    generalize (tile (hot a k))[i.val]?.getD false=b
    cases b <;> rfl

theorem scans (w : Word) (k : Nat) :
    let x := install.row (letters w)
    let t := clock k
    (scanX (run x t) t w.length,scanY (run x (t+145)) (t+145) w.length)=
      ((Code.epoch (start w) (2*k)).tape,(Code.epoch (start w) (2*k+1)).tape) := by
  rw [at_X,at_Y]
  exact Prod.ext (portion [] w k).1 (portion [] w k).2

theorem from_Y (w : Word) (k : Nat) :
    let y := run (install.row (letters w)) (clock k+145)
    scanX (run y 809) (clock (k+1)) w.length=(Code.epoch (start w) (2*k+2)).tape := by
  dsimp only
  rw [←run_add,show clock k+145+809=clock (k+1) by unfold clock;omega,
    show 2*k+2=2*(k+1) by omega]
  exact congrArg Prod.fst (scans w (k+1))

end Rule30.TrackFugue
