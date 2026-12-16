import Rule30.PentaMirrorDriftRail

/-! On arrival each panel uses one ordinary data cell and a fixed
polarity. It opens only when the unmodified marker row is locally lit.
Only the westbound line still uses an auxiliary shift. -/
namespace Rule30.Penta.Mirror.Drift
set_option Elab.async false
set_option maxRecDepth 4096

def bias (p : Nat → Color) (i : Nat) :=
  (HiddenTile.clock false (i + (if p i=.prior then 2 else 1))).testBit 25

structure State where
  strip : Roll.Strip
  east : Row
  west : Bits

def freshLine (D N : Nat) (enable : Bool) (a : Bits) : State :=
  ⟨Roll.pack D N (Roll.seed enable),stock,a⟩

def bounce (p : Nat → Color) (s : State) (i : Nat) :=
  Roll.pass p s.strip i && (s.east i ^^ bias p i)

def update (w : Nat → Nat) (p : Nat → Color) (s : State) (x : Bool) : State :=
  ⟨Roll.turn w s.strip,step (inject s.east x),
    fun i => s.west (i+1) || bounce p s (i+1)⟩

def line (D N : Nat) (enable : Bool) (a b : Bits) : Nat → State
  | 0 => freshLine D N enable a
  | t+1 => update (Roll.size D N) (Roll.panel D N) (line D N enable a b t) (b t)

variable {D N : Nat} (g : Good D N) (e : Bool) (a b : Bits)

theorem dataRow (t : Nat) :
    (line D N e a b t).east=travel b t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [line,update,travel];dsimp only;rw [ih]

include g

theorem markerRow (t : Nat) :
    (line D N e a b t).strip=Roll.pack D N (run (Roll.seed e) t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [line,update];dsimp only;rw [ih,Roll.physical g,run]

theorem selected (k : Nat) :
    let t := date D N k
    let i := place D N k
    (travel b t i ^^ bias (Roll.panel D N) i)=b (send k) := by
  have h := coords g k
  unfold early at h
  have u := (corresponding k).2.2
  dsimp only
  rw [transfer _ k _ _ (by omega) (by unfold early;omega)]
  have m : bias (Roll.panel D N) (place D N k) =
      (HiddenTile.clock false (date D N k+offset k)).testBit 25 := by
    rw [bias,Roll.location g,flash]
    unfold HiddenTile.clock
    split
    · rw [if_neg (by decide),show (place D N k+1)%17=(date D N k+offset k)%17 by omega]
    rw [if_pos rfl,show (place D N k+2)%17=(date D N k+offset k)%17 by omega]
  rw [m,invert]

theorem reflected (t i : Nat) :
    bounce (Roll.panel D N) (line D N e a b t) i=true ↔
      e=true ∧ ∃k,t=date D N k ∧ i=place D N k ∧ b (send k)=true := by
  rw [bounce,Bool.and_eq_true,markerRow g,Roll.hits g,dataRow]
  constructor
  · rintro ⟨⟨y,k,rfl,rfl⟩,p⟩
    exact ⟨y,k,rfl,rfl,(selected g b k).symm.trans p⟩
  rintro ⟨y,k,rfl,rfl,p⟩
  exact ⟨⟨y,k,rfl,rfl⟩,(selected g b k).trans p⟩

end Rule30.Penta.Mirror.Drift
