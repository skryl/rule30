import Rule30.TrackChimeFrostStripWarm

/-! A single finite radius-one rule from a constant auxiliary row.
In the running phase the contacts use the 17-tick trail of the
actual binary projection. The auxiliary records discard their bit. -/
namespace Rule30.TrackChime.Frost.Strip
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

abbrev Mode (p : CTS.Program) := Sum (Fin 17 × Window) (Tile p)
abbrev Site (p : CTS.Program) := Bool × History × Mode p

theorem small (p : CTS.Program) : Fabric.Small (Site p) := by
  letI := finite p
  infer_instance

variable {p : CTS.Program}

def save (a : Tile p) : Tile p := ({a.1 with bit := false},a.2)

def cold (x : Site p) : Row :=
  match x.2.2 with
  | .inl (t,v) => view t.val v x.1
  | .inr _ => fun _ => false

def hot (x : Site p) : Tile p :=
  match x.2.2 with
  | .inl _ => blank p
  | .inr a => ({a.1 with bit := x.2.1 16},a.2)

def logic (l c r : Site p) : Mode p :=
  match c.2.2 with
  | .inl (t,_) =>
    let w := slide (cold l) (cold c) (cold r)
    if h : t.val+1<17 then .inl (⟨t.val+1,h⟩,w)
    else .inr (save (code p (extend w)))
  | .inr _ => .inr (save (rule (hot l) (hot c) (hot r)))

def step (l c r : Site p) : Site p :=
  (localRule l.1 c.1 r.1,push c.2.1 c.1,logic l c r)

def runSite (y : Int → Site p) : Nat → Int → Site p
  | 0 => y
  | t+1 => fun i => step (runSite y t (i-1)) (runSite y t i) (runSite y t (i+1))

theorem independent (y : Int → Site p) (t : Nat) (i : Int) :
    (runSite y t i).1=run (fun j => (y j).1) t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => simp only [runSite,step,run,Rule30.step,ih]

def heard (a : Site p) :=
  match a.2.2 with
  | .inl _ => false
  | .inr x => alarm x

variable (p : CTS.Program) (x : Row)

def make (b : Bool) : Site p := (b,clearHistory,.inl (0,empty))
def start (i : Int) := make p (x i)
def orbit := runSite (start p x)

theorem uniform (y : Row) (i j : Int) : (start p x i).2=(start p y j).2 := rfl

theorem binary (t : Nat) (i : Int) : (orbit p x t i).1=run x t i :=
  independent _ _ _

theorem ordinary (t : Nat) (i : Int) :
    orbit p x (t+1) i=step (orbit p x t (i-1)) (orbit p x t i) (orbit p x t (i+1)) := rfl

theorem samples (t : Nat) (i : Int) : (orbit p x t i).2.1=history x t i := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [ordinary,step,ih,binary,history]

def loadingAt (t : Nat) (h : t<17) (i : Int) : Mode p :=
  .inl (⟨t,h⟩,snapshot x t i)

theorem collect (t : Nat) (h : t<17) (i : Int)
    (e : ∀j,(orbit p x t j).2.2=loadingAt p x t h j) :
    (orbit p x (t+1) i).2.2=
      if l : t+1<17 then loadingAt p x (t+1) l i
      else .inr (save (code p (extend (snapshot x (t+1) i)))) := by
  simp only [ordinary,step,logic,cold,e,loadingAt,binary,snapshot]

theorem waiting (t : Nat) (h : t<17) (i : Int) :
    (orbit p x t i).2.2=loadingAt p x t h i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => rw [collect _ _ _ (by omega) _ (ih (by omega)),dif_pos h]

theorem silent (t : Nat) (l : t<17) (i : Int) : heard (orbit p x t i)=false := by
  rw [heard,waiting _ _ _ l]
  rfl

theorem readyAt (i : Int) :
    (orbit p x 17 i).2.2=.inr (save (decodeAt p x i)) := by
  rw [collect _ _ 16 (by decide) _ (waiting _ _ _ (by decide)),dif_neg (by decide),localCode]

end Rule30.TrackChime.Frost.Strip
