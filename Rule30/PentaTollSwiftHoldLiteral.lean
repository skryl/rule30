import Rule30.PentaTollSwiftHoldAlphabet

/-! One literal eastern flag per possible initial symbol per period.
The first L periods are blank and the next L each have exactly
one high. The addressing rule is fixed independently of the input. -/
namespace Rule30.Penta.Toll.Swift.Hold.Literal
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def flag (w : List Token) (n : Nat) :=
  if w.length≤n/16 then
    if h : n/16-w.length<w.length then decide (n%16=rank w[n/16-w.length])
    else false
  else false

theorem flag_iff (w : List Token) (n : Nat) :
    flag w n=true ↔ ∃i,∃h : i<w.length,n/16=w.length+i ∧ n%16=rank w[i] := by
  rw [flag]
  constructor
  · intro a
    split at a
    · split at a
      · rename_i h
        exact ⟨_,h,by omega,of_decide_eq_true a⟩
      contradiction
    contradiction
  rintro ⟨i,h,r,s⟩
  rw [if_pos (by omega),dif_pos (by omega),decide_eq_true_eq]
  have e : n/16-w.length=i := by omega
  subst i
  exact s

def east (x : Row) (g : Nat) := x (8+↑(point g))
def index (g : Nat) := g-Nine.fixed.period/3
def date (g : Nat) := if select g then 0 else length*(index g/3)+offset (index g%3)
def place (g : Nat) : Int := if select g then 8+↑(point g) else -1

theorem raw (x : Row) (g : Nat) : Uses select east x g=run x (date g) (place g) := by
  rw [Uses,date,place]
  cases s : select g with
  | false => rfl
  | true =>
    obtain ⟨_,h⟩ := location s
    have e : Nine.fixed.fromEast (3*g+2)=true := by
      rw [h]
      exact Nine.fixed.rootEast _ _
    rw [e]
    rfl

theorem inside (g : Nat) (l : 0<g) :
    date g+(place g-220).natAbs+300000≤417222*g-344 := by
  rw [date,place]
  split
  · rename_i a
    have r := small (location a).1
    have b : epoch g≤3*g+2 := Nat.div_le_self _ _
    unfold point
    omega
  have a (i : Nat) : offset i≤69545 := by unfold offset;split <;> first | decide | split <;> decide
  have b := a (index g%3)
  unfold length index at *
  omega

variable (p : Two.CM.Table) (σ : Two.CM.State)

def payload := List.ofFn (fun i : Fin (32*(encode p σ).length) => flag (encode p σ) i.val)
def board := (stock Preload.zeros).row (payload p σ)

theorem size : (payload p σ).length=32*(encode p σ).length := List.length_ofFn

theorem loaded : Fits (board p σ) cards := periodic.ready _ _

theorem reads (n : Nat) : board p σ (8+↑n)=flag (encode p σ) n := by
  have b := eastBit cards Nine.fixed.period Preload.zeros (payload p σ) n
  rw [board,stock,b]
  split
  · simp only [payload,List.getElem_ofFn]
  rename_i l
  rw [size] at l
  have z : flag (encode p σ) n=false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,flag_iff]
    rintro ⟨i,h,v,_⟩
    omega
  rw [z]
  simp [Period.read,Preload.zeros]

theorem initial (i : Nat) (l : i<(encode p σ).length) : (encode p σ)[i]∈options :=
  subset _ _ (List.getElem_mem l)

theorem covers (g : Nat) (h : preload p σ g=true) : select g=true := by
  obtain ⟨i,l,r⟩ := (Nine.fixed.seedBit_iff _ _).mp h
  exact (chosen (initial p σ i l) r).1

theorem content (g : Nat) (b : select g=true) : east (board p σ) g=preload p σ g := by
  obtain ⟨m,r⟩ := location b
  have a := small m
  have d : point g/16=epoch g := by unfold point;omega
  have e : point g%16=rank (token g) := by unfold point;omega
  rw [east,reads,Bool.eq_iff_iff,flag_iff,d,e,preload,Nine.Code.startBit,Nine.Code.seedBit_iff]
  constructor
  · rintro ⟨i,h,l,u⟩
    exact ⟨i,h,by rw [←l,←exactRank m (initial p σ i h) u];exact r⟩
  rintro ⟨i,h,u⟩
  obtain ⟨_,q,v⟩ := chosen (initial p σ i h) u
  exact ⟨i,h,v,congrArg rank q⟩

def Arrives (x : Row) :=
  ∀g,0<g → enabled g → run x (417222*g-344) 220=run x (date g) (place g)

theorem returns (h : Arrives (board p σ)) : Returns p σ (board p σ) := by
  apply equipped (loaded p σ) (covers p σ) (content p σ)
  intro g l a
  rw [sample,if_neg (by omega),raw]
  exact h g l a

theorem reduction (h : Arrives (board p σ)) :
    let x := board p σ
    (∀t,sparse (run x) t ↔ plate.fires (run x t)) ∧
    (plate.eventually x ↔ Two.CM.Terminates p σ) ∧
    ((∀n,∃t,n≤t ∧ sparse (run x) t) ↔ Two.CM.Terminates p σ) :=
  stationary _ _ (returns p σ h)

end Rule30.Penta.Toll.Swift.Hold.Literal
