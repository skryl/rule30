import Rule30.BobbinLogicTailPrimeEpochSwitchStripHeadMove

/-! Two header bits and eight data bits determine every first return.
Each of the seven outcomes changes the live width by a different amount. -/
namespace Rule30.WriteChain.Strip.Head

def path (g h i j : Bool) : Path :=
  if g && (h || i) then .stop else if g || h then .turn else
  if i then .one else if j then .two else .turn

def select (w : Word) := path (atBit w 6) (atBit w 7) (atBit w 8) (atBit w 9)

def code (w : Word) : Nat × Nat :=
  if Test w then (2,0) else if atBit w 4 then (3,1) else if atBit w 5 then
    let z := extra (select w)
    (z.1+2,2+z.2)
  else (2,1)

private def check (u v a b : Bool) : Path → Bool
  | .stop => u
  | .one => !(u || v || a)
  | .turn => !u && v
  | .two => !u && !v && a && !b

private theorem accepted (w : Word) (p : Path) :
    Fits w p ↔ check (atBit w 2) (atBit w 3) (atBit w 4) (atBit w 5) p=true := by
  cases p <;> simp [Fits,check,and_assoc]

variable {w : Word}

private theorem afterClear (h : Pair w false false) (e : atBit w 4=false)
    (f : atBit w 5=true) :
    let z := tick (tick w)
    skip (tick w)=2 ∧ atBit z 0=true ∧ atBit z 1=false ∧ Fits z (select w) := by
  have s := Nat.le_antisymm (cap (clean (raw true w))) (h.clear e f)
  change skip (tick w)=2 at s
  have g : pad (skip (tick w)) (tick (tick w))=raw true (tick w) := join _
  rw [s] at g
  have u (j : Nat) : atBit (tick (tick w)) j=atBit (raw true (raw true w)) (j+4) := by
    rw [←holds h.1.still,←g]
    rfl
  refine ⟨s,?_⟩
  simp only [accepted,u,select,atRaw,atBit,h.1.1,h.1.2,h.2.1,h.2.2,e,f]
  generalize atBit w 6=a
  generalize atBit w 7=b
  generalize atBit w 8=c
  generalize atBit w 9=d
  generalize atBit w 10=i
  generalize atBit w 11=j
  revert a b c d i j
  decide +kernel

theorem clear (h : Pair w false false) (e : atBit w 4=false) (f : atBit w 5=true) :
    Hit w ((extra (select w)).1+2) (2+(extra (select w)).2) := by
  obtain ⟨s,a,b,k⟩ := afterClear h e f
  have d := follow (w:=tick (tick w)) (clean _) a b k
  exact (d.before a s).begin h.1

theorem first (h : Ready w) : Hit w (code w).1 (code w).2 := by
  rw [code]
  cases t : Test w with
  | true => exact read h t
  | false =>
    have p : Pair w false false := ⟨h,by simpa [Test] using t⟩
    cases e : atBit w 4 with
    | true => exact turn p e
    | false =>
      cases f : atBit w 5 with
      | true => exact clear p e f
      | false => exact stay p e f

theorem duration (w : Word) : 2≤(code w).1 ∧ (code w).1≤4 ∧ (code w).2≤4 := by
  unfold code
  cases Test w <;> cases atBit w 4 <;> cases atBit w 5 <;> cases select w <;> decide

end Rule30.WriteChain.Strip.Head
