import Rule30.PentaTollSwiftWakeLineSeed

/-!
A repeated ordered channel. All writes at one station precede every
read at the next station. The same generated bits arrive in order,
and each immediately drives an actual Rule 30 gate. A diagnostic
tests that changing just a bit at transmission would change both
its arrival and the following gate. The transmission theorem itself
makes no changes to the row.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Line
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

variable {w : List Bool} {i j : Nat}

def date (w : List Bool) (m j : Nat) := base w.length m+take j
def place (w : List Bool) (m : Nat) : Int := ↑(base w.length m)+4
def wire (w : List Bool) (m j : Nat) :=
  run (seed w) (date w m j) (place w m)

theorem sender (l : j<w.length) (m : Nat) :
    let x := node w m
    run x (send j) 5=carry w j ∧ run x (send j) 4=bit w j ∧
    run x (send j+1) 5=nand w j ∧ run x (send j+2) 5=sum w j ∧
    run x (send j+1) 2=carry w (j+1) := by
  dsimp only
  repeat rw [same w m _ _ (by unfold duration send;omega)]
  exact outgoing w j

theorem receiver (l : j<w.length) (m : Nat) :
    let x := node w m
    run x (take j) 5=nand w j ∧ run x (take j) 4=sum w j ∧
    run x (take j+1) 5=(!sum w j) ∧
    run x (take j+2) 5=(!(carry w j || bit w j)) ∧
    run x (take j+2) 3=carry w (j+1) := by
  dsimp only
  repeat rw [same w m _ _ (by unfold duration take send;omega)]
  exact incoming w j

theorem feedback (l : j+1<w.length) (m : Nat) :
    let x := node w m
    run x (send (j+1)) 5=run x (take j+2) 3 ∧
    run x (take j+2) 3=run x (send j+1) 2 ∧
    run x (send (j+1)+2) 5=(run x (take j+2) 3 ^^ bit w (j+1)) := by
  have s := sender (w:=w) (j:=j) (by omega) m
  have v := receiver (w:=w) (j:=j) (by omega) m
  have a := sender l m
  refine ⟨a.1.trans v.2.2.2.2.symm,v.2.2.2.2.trans s.2.2.2.2.symm,?_⟩
  rw [a.2.2.2.1,v.2.2.2.2,sum]

theorem written (l : j<w.length) (m : Nat) :
    wire w m j=run (node w m) (send j+2) 5 ∧ wire w m j=sum w j := by
  have a : wire w m j=sum w j :=
    (physical w m (take j) 4).symm.trans (receiver l m).2.1
  exact ⟨a.trans (sender l m).2.2.2.1.symm,a⟩

theorem order (w : List Bool) (m : Nat) (l : i<j) : date w m i<date w m j := by
  unfold date take send
  omega

theorem afterBatch (l : i<w.length) (m j : Nat) :
    date w m i+2<date w (m+1) j := by
  have a := room w.length
  unfold duration at a
  unfold date base take send
  rw [Nat.mul_succ]
  omega

theorem shift (w : List Bool) (m j : Nat) :
    date w (m+1) j=date w m j+lag w.length ∧
    place w (m+1)=place w m+↑(lag w.length) := by
  unfold date place base
  rw [Nat.mul_succ]
  constructor <;> omega

theorem arrival (l : j<w.length) (m : Nat) :
    wire w (m+1) j=wire w m j ∧
    run (seed w) (date w (m+1) j+1) (place w (m+1)+1)=(!wire w m j) := by
  constructor
  · exact (written l (m+1)).2.trans (written l m).2.symm
  have v := (receiver l (m+1)).2.2.1
  rw [physical,←Nat.add_assoc] at v
  rw [(written l m).2,date,place,Int.add_assoc]
  exact v

/-- The earlier XOR bit reaches the second input of the next station,
where its paired NAND bit also appears as the first input. -/
theorem operates (l : j<w.length) (m : Nat) :
    let a := node w m
    let z := node w (m+1)
    run z (take j) 4=run a (send j+2) 5 ∧
    run z (take j) 5=run a (send j+1) 5 ∧
    run z (take j+2) 5=(run a (send j+1) 5 ^^ run a (send j+2) 5) := by
  have u := sender l m
  have v := receiver l (m+1)
  refine ⟨v.2.1.trans u.2.2.2.1.symm,v.1.trans u.2.2.1.symm,?_⟩
  rw [v.2.2.2.1,u.2.2.1,u.2.2.2.1,nand,sum,carry]
  cases carry w j <;> cases bit w j <;> rfl

private theorem transfer {x y : Row} {p : Int} (d : Nat)
    (e : ∀ i>p,y i=x i) :
    Ruler.frame y d p=(y p ^^ (x p ^^ Ruler.frame x d p)) := by
  by_cases g : y p=x p
  · have s (i : Int) (l : i≥p) : y i=x i := by
      by_cases f : i=p
      · rw [f];exact g
      exact e _ (by omega)
    simp [(Ruler.same s d p (Int.le_refl _)),g]
  have a := (Ruler.front (x:=y) (y:=x) (j:=p) ⟨g,e⟩ d).1
  exact (show ∀ a b c d : Bool, a≠b → c≠d → c=(a ^^ (b ^^ d)) by decide)
    _ _ _ _ g a

/-- Single-site sensitivity on the exact path from transmission to
reception and the next gate. This diagnostic is separate from the
ordinary run. All sites on the west of the source may vary as well. -/
theorem sensitive (l : j<w.length) (m : Nat) {y : Row}
    (e : ∀ i>place w m,y i=run (seed w) (date w m j) i) :
    run y (lag w.length) (place w (m+1))=y (place w m) ∧
    run y (lag w.length+1) (place w (m+1)+1)=(!y (place w m)) := by
  obtain ⟨a,b⟩ := arrival l m
  obtain ⟨f,g⟩ := shift w m j
  unfold wire at a b
  rw [g, f, run_add] at a
  rw [g, f, Nat.add_assoc, run_add (seed w) (date w m j),
    Int.add_assoc,show ↑(lag w.length)+1=(↑(lag w.length+1:Nat):Int) by omega] at b
  rw [g,Int.add_assoc,show ↑(lag w.length)+1=(↑(lag w.length+1:Nat):Int) by omega]
  have u := transfer (lag w.length) e
  have v := transfer (lag w.length+1) e
  unfold Ruler.frame at u v
  rw [a] at u
  rw [b] at v
  rw [u,v]
  simp

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Line
