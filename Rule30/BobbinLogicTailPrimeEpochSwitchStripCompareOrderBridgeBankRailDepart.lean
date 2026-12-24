import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailCarry

/-! Find an actual departure after the previous write. The source
persists while the receiver settles. The finite lookup uses only
the unmodified trajectory. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail
open Trio (bit)

def mark (x : Row) (j p u : Nat) :=
  Carrier.sample x u (↑j-2) != Carrier.sample x (u+p) (↑j-2)

def scan (x : Row) (j p u : Nat) : Nat → Nat
  | 0 => u
  | n+1 => if mark x j p u then u else scan x j p (u+1) n

def distance (x : Row) (t n m : Nat) := (dest x t m-dest x t n-2)/2

def earliest (x : Row) (t m w : Nat) := max (w+1) (fromTime x t m)

def launch (x : Row) (t n m w : Nat) :=
  let d := distance x t n m
  let j := dest x t m
  scan x j (span n) (earliest x t m w+d) j-d

def polarity (x : Row) (t n m w : Nat) :=
  let u := launch x t n m w
  bit x (dest x t n) u ^^ source x (u+distance x t n m) (dest x t m)

def compatible (x : Row) (t n m : Nat) :=
  n<m ∧ dest x t n%2=dest x t m%2

variable {x : Row} {j p u r t n m : Nat} {a : Nat → Bool} {q : Bool}

theorem criterion : mark x j p u=true ↔ source x u j≠source x (u+p) j := by
  simp [mark,Carrier.sample_eq,source]

theorem finds (h : ∃v : Nat,u≤v ∧ v<u+r ∧ source x v j≠source x (v+p) j) :
    let y := scan x j p u r
    u≤y ∧ y<u+r ∧ source x y j≠source x (y+p) j := by
  induction r generalizing u with
  | zero => obtain ⟨v,g,w,_⟩ := h;omega
  | succ r ih =>
    dsimp only
    rw [scan]
    split
    · exact ⟨Nat.le_refl _,by omega,criterion.mp (by assumption)⟩
    rename_i bad
    obtain ⟨v,l,e,z⟩ := h
    have f : u≠v := by rintro rfl;exact bad (criterion.mpr z)
    obtain ⟨b,c,d⟩ := ih (u:=u+1) ⟨v,by omega,by omega,z⟩
    exact ⟨by omega,by omega,d⟩

theorem spacing (h : installed x t r a q) (g : compatible x t n m) :
    dest x t m=dest x t n+2*distance x t n m+2 := by
  have z := (positions h g.1).order
  have f := g.2
  unfold distance
  omega

theorem departure (h : installed x t r a q) (g : compatible x t n m) (w : Nat) :
    let u := launch x t n m w
    let d := distance x t n m
    let j := dest x t m
    earliest x t m w≤u ∧ u<earliest x t m w+j ∧
      source x (u+d) j≠source x (u+d+span n) j := by
  let e := earliest x t m w
  let d := distance x t n m
  let j := dest x t m
  have b : fromTime x t m≤e := Nat.le_max_right _ _
  obtain ⟨l,z,f⟩ := finds (witness (positions h g.1) (u:=e+d) (by omega))
  change e+d≤scan x j (span n) (e+d) j at l
  change scan x j (span n) (e+d) j<e+d+j at z
  change e≤scan x j (span n) (e+d) j-d ∧
    scan x j (span n) (e+d) j-d<e+j ∧ _
  refine ⟨by omega,by omega,?_⟩
  dsimp only [launch]
  rw [Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left _ _) l)]
  exact f

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail
