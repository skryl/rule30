import Rule30.TrackSpoolDuoPathFold

/-! Count only genuine controller cells while proving the two
seam tests. Projection of a release depends on its global bit.
Before/after carries still affect the unprojected binary tape. -/
namespace Rule30.TrackSpool.Duo.Twins.Path
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
set_option Elab.async false
set_option maxHeartbeats 500000

variable {n : Nat} (p : Program (Fin n))

def cells : Tape n → List (Cell n)
  | [] => []
  | .cell _ x::v => x :: cells v
  | _::v => cells v

theorem cellsAppend (u v : Tape n) : cells (u++v)=cells u++cells v := by
  induction u with
  | nil => rfl
  | cons t u ih => cases t <;> simp [cells,ih]

theorem cellsJunk (k : Nat) : cells (List.replicate k (Sym.junk : Sym (Cell n)))=[] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ];exact ih

theorem cellsMap (v : List (Cell n)) : cells (v.map (.cell false))=v := by
  induction v with
  | nil => rfl
  | cons x v ih => rw [List.map_cons,cells,ih]

theorem cellsEmit (l : Lane) (b : Bool) (x : Cell n) :
    let c := Twin.controller p
    cells (Track.expand c ((Twin.symbols n).extra c) l (.cell b x))=
      c.output (Track.signal c l x) x := by
  dsimp only
  cases h : (Twin.controller p).output (Track.signal (Twin.controller p) l x) x
  <;> simp [Track.expand,Track.parts,h,Track.mark,cells,cellsAppend,cellsJunk,cellsMap]

def releaseLetter (g : Bool) (x : Cell n) :=
  let c := Twin.controller p
  c.output (Track.signal c (lane ⟨.broadcast,g⟩ false) x) x

theorem cellsRelease (g a : Bool) (v : Tape n) :
    cells (pass p ⟨.broadcast,g⟩ a v)=(cells v).flatMap (releaseLetter p g) := by
  induction v generalizing a with
  | nil => rfl
  | cons t v ih =>
    rw [pass,walk,cellsAppend,←pass,ih,table,expandAt]
    cases t with
    | cell b x =>
      rw [cellsEmit,cells,List.flatMap_cons]
      congr 1
      unfold releaseLetter
      cases g <;> cases a <;> cases h : (Twin.controller p).kind x <;>
        simp [lane,Track.signal,h]
    | _ => simp [Track.expand,Track.parts,cells,cellsAppend,cellsJunk]

theorem liveMode {q : Fin n} (l : p q≠.halt) :
    Twin.mode (p q)=.localStep ∨ Twin.mode (p q)=.prefix := by
  cases h : p q <;> first | exact Or.inl rfl | exact Or.inr rfl | contradiction

theorem tokenEvent {q : Fin n} (l : p q≠.halt) (b : Bool) (t : Twin.Token) :
    event (Twin.controller p) (.cell b (.token q t))=Twin.hit (Twin.axis (p q)) t := by
  rcases liveMode p l with k|k <;> simp [event,Twin.controller,Twin.action,k,Twin.flag]

theorem carried {q : Fin n} (l : p q≠.halt) {v : Tape n} {u : Twin.Bank}
    (e : cells v=u.map (.token q)) (b : Bool) :
    carry (Twin.controller p) b v=Twin.finishBit (Twin.axis (p q)) b u := by
  induction v generalizing b u with
  | nil => cases u <;> first | rfl | contradiction
  | cons t v ih =>
    cases t with
    | cell h x =>
      cases u with
      | nil => contradiction
      | cons a u =>
        rw [cells,List.map_cons,List.cons.injEq] at e
        rw [carry,e.1,tokenEvent p l,Twin.finishBit]
        exact ih e.2 _
    | _ => simp only [carry,event,Bool.xor_false];exact ih e b

end Rule30.TrackSpool.Duo.Twins.Path
