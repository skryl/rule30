import Rule30.CompassRepeat

/-!
A free part of the evolving right word supplies a live input. The
low five bits of the moving head are certified. The next three may
vary. They form an ordinary Boolean gate at the same place each pass.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake
open Ruler
open Motion (Tape Left)
open Dispatch (makeColumn)

def near (t : Nat) :=
  if t<950 then stock t (-658) ^^ true else decide (t=952)
def far (t : Nat) :=
  if t<950 then stock t (-657) else decide (t=952)
def leads (w : Tape) : Nat → Nat → Bool
  | 0 => far
  | 1 => near
  | n+2 => makeColumn 953 (arm w (n+1)) (leads w (n+1)) (leads w n)

def tile (n : Nat) := stock 0 (-1-n) ^^ decide (n=657)
def sample (w : Tape) (n : Nat) :=
  if n<658 then tile n else leads w (n-658+2) 0

def test (a b c : Bool) := !(a && (b || c))
def signal (x : Row) := test (run x 950 297) (run x 950 298) (run x 950 299)

variable {x : Row} {w : Tape}

theorem copy (h : Ready 1 (sample w) x) (t : Nat) (j : Int) (lo : -657≤j) :
    frame x t j=frame (full false x) t j := by
  apply Ruler.same (a:= -657) _ _ _ lo
  intro k hk
  rw [full]
  split
  · have e := h.2 (-1-k).toNat
    rw [show (-1:Int)-↑(-1-k).toNat=k by omega,sample,if_pos (by omega),tile,
        show (-1:Int)-↑(-1-k).toNat=k by omega,decide_eq_false (by omega :
          (-1-k).toNat≠657)] at e
    simpa using e
  rfl

theorem flipped (h : Ready 1 (sample w) x) (t : Nat) :
    frame x t (-658)=!(frame (full false x) t (-658)) := by
  induction t with
  | zero =>
    have e := h.2 657
    rw [sample,if_pos (by decide),tile] at e
    rw [origin,origin,full,if_pos (by decide)]
    exact e.trans (by decide)
  | succ t ih =>
    rw [add,add,tick,tick,ih,copy h t _ (by decide),copy h t _ (by decide)]
    simp [Bool.not_xor]

private theorem lane (h : Record 1 x) : Lane .right (full false x) 0 197 := h.noKick

private theorem flippedWord (u y : Row) (h : Fits y (-658) 5 17)
    (m : u (-658)=(!y (-658))) (r : ∀ j, -657≤j → u j=y j) :
    Fits u (-658) 5 16 := by
  intro i hi
  by_cases z : i=0
  · subst i
    have e : y (-658)=true := h 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero,m,e]
    rfl
  rw [r _ (by omega),h i hi]
  rcases (show i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl <;> decide

theorem head (h : Ready 1 (sample w) x) :
    Fits (frame x 950) (-658) 5 16 :=
  flippedWord _ _ ((lane h.1).right 95).1.2.1.1 (flipped h 950) (copy h 950)

theorem early (h : Ready 1 (sample w) x) (t : Nat) (lt : t<950) :
    frame x t (-658)=near t ∧ frame x t (-657)=far t := by
  have e := (lane h.1).margin 95 t lt
  rw [copy h _ (-657) (by decide),flipped h,e _ (by decide),e _ (by decide),
    near,far,if_pos lt,if_pos lt,Nat.zero_add]
  simp

theorem cascade (h : Ready 1 (sample w) x) :
    let r := run x 950
    let u := run x 952
    r 292=false ∧ r 293=false ∧ r 294=false ∧ r 295=false ∧ r 296=true ∧
    run x 951 293=false ∧ run x 951 294=false ∧
    u 294=true ∧ u 295=true ∧ u 296=false ∧ u 297=(!signal x) ∧
    run x 953 295=false ∧ run x 953 296=signal x := by
  let r := run x 950
  obtain ⟨h0,h1,h2,h3,h4⟩ : r 292=false ∧ r 293=false ∧ r 294=false ∧
      r 295=false ∧ r 296=true := ⟨head h 0 (by decide),head h 1 (by decide),
      head h 2 (by decide),head h 3 (by decide),head h 4 (by decide)⟩
  have e : run x 951 293=false ∧ run x 951 294=false ∧ run x 951 295=true ∧
      run x 951 296=true ∧ run x 951 297=(!(r 297 || r 298)) ∧
      run x 951 298=(r 297 ^^ (r 298 || r 299)) := by
    change (r 292 ^^ (r 293 || r 294))=false ∧ (r 293 ^^ (r 294 || r 295))=false ∧
      (r 294 ^^ (r 295 || r 296))=true ∧ (r 295 ^^ (r 296 || r 297))=true ∧
      (r 296 ^^ (r 297 || r 298))=_ ∧ _
    rw [h0,h1,h2,h3,h4]
    simp
    rfl
  obtain ⟨b,c,d,f,g,i⟩ := e
  have u : run x 952 294=true ∧ run x 952 295=true ∧ run x 952 296=false ∧
      run x 952 297=(!signal x) := by
    let z := run x 951
    change (z 293 ^^ (z 294 || z 295))=true ∧ (z 294 ^^ (z 295 || z 296))=true ∧
      (z 295 ^^ (z 296 || z 297))=false ∧ (z 296 ^^ (z 297 || z 298))=
      (!test (r 297) (r 298) (r 299))
    unfold z
    rw [b,c,d,f,g,i]
    cases r 297 <;> cases r 298 <;> cases r 299 <;> decide
  obtain ⟨l,m,n,p⟩ := u
  refine ⟨h0,h1,h2,h3,h4,b,c,l,m,n,p,?_⟩
  let z := run x 952
  change (z 294 ^^ (z 295 || z 296))=false ∧ (z 295 ^^ (z 296 || z 297))=signal x
  unfold z
  rw [l,m,n,p]
  simp

theorem paths (h : Ready 1 (sample w) x) (t : Nat) (lt : t<953) :
    frame x t (-658)=near t ∧ frame x t (-657)=far t := by
  by_cases a : t<950
  · exact early h t a
  obtain ⟨b,c,_,_,_,d,e,f,g,_⟩ := cascade h
  rcases (show t=950 ∨ t=951 ∨ t=952 by omega) with rfl|rfl|rfl
  · exact ⟨b,c⟩
  · exact ⟨d,e⟩
  · exact ⟨f,g⟩

end Rule30.Rotor.Front.Pair.Compass.Port.Wake
