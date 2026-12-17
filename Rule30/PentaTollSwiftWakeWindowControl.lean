import Rule30.PentaTollSwiftWakeWindowPair

/-!
The increment is an operation on the two physical bits. At any
window the strict eastern suffix suffices for the same update on
all four settings of the pair. The observed orbit needs no edits.
A separate comparison of two ordinary runs exhibits different
next values after the two-bit one-site readings have agreed.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Window
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

variable {x : Row} {q b : Bool}

private theorem drive {y z : Row} {j : Int} (d : Nat) (e : ∀ k>j, y k=z k) :
    Ruler.frame y d j=(y j ^^ (z j ^^ Ruler.frame z d j)) := by
  by_cases a : y j=z j
  · have s (i : Int) (l : i≥j) : y i=z i := by
      by_cases g : i=j
      · rw [g];exact a
      exact e _ (by omega)
    simp [(Ruler.same s d j (Int.le_refl _)),a]
  have h := (Ruler.front (x:=y) (y:=z) (j:=j) ⟨a,e⟩ d).1
  exact (show ∀ a b c d : Bool,a≠b → c≠d → c=(a ^^ (b ^^ d)) by decide) _ _ _ _ a h

/-- Use moving coordinates 3 and 4, the physical cells at sites
elapsed(m)+5 and elapsed(m)+6 on tick elapsed(m)+2. -/
def current (x : Row) (m : Nat) := Ruler.frame x (date m 1)

theorem actual (e : Loaded x q b) (m : Nat) :
    Ruler.frame (current x m) (width m) 4=(!current x m 4) ∧
    Ruler.frame (current x m) (width m) 3=(current x m 3 ^^ current x m 4) := by
  have a := (low e m).2
  have c := high e m
  rw [nearby,nearby] at a
  rw [framed,framed,nearby,show 4-↑(1:Nat)=(3:Int) by decide] at c
  have d : date (m+1) 1=date m 1+width m := by rw [date,date,step];omega
  rw [d,Ruler.add] at a c
  exact ⟨a,c⟩

theorem controlled (e : Loaded x q b) (m : Nat) {y : Row}
    (same : ∀ j>4,y j=current x m j) :
    Ruler.frame y (width m) 4=(!y 4) ∧
    Ruler.frame y (width m) 3=(y 3 ^^ y 4) := by
  obtain ⟨a,c⟩ := actual e m
  constructor
  · rw [drive _ same,a]
    simp
  by_cases u : y 4=current x m 4
  · have d (j : Int) (l : j>3) : y j=current x m j := by
      by_cases g : j=4
      · rw [g];exact u
      exact same _ (by omega)
    rw [drive _ d,c,u]
    simp
  let z := Ruler.frame x (date m 1+64)
  have upper : Rightmost z (current x m) 4 := by
    have g : Rightmost (Ruler.frame x 64) x 4 := e.tap ⟨6,by decide⟩
    rw [show z=Ruler.frame x (date m 1+64) from rfl,Nat.add_comm,Ruler.add]
    exact Ruler.front g _
  have d (j : Int) (l : j>3) : y j=z j := by
    by_cases g : j=4
    · rw [g]
      exact (show ∀ a b c : Bool,a≠c → b≠c → a=b by decide) _ _ _ u upper.1
    exact (same _ (by omega)).trans (upper.2 _ (by omega)).symm
  have p : Ruler.frame z (width m) 3=current x m 3 := by
    unfold z current
    rw [←Ruler.add,show date m 1+64+width m=date m 1+256*(m+1) by unfold width;omega]
    exact e.repeats _ _ _ (by decide)
  have v : Ruler.frame (current x m) (width m) 3≠z 3 := by
    have g : Rightmost (Ruler.frame x 128) x 3 := e.tap ⟨7,by decide⟩
    have f := (Ruler.front g (date m 1+64)).1
    rw [←Ruler.add] at f
    unfold current z
    rw [←Ruler.add,show date m 1+width m=128+(date m 1+64)+256*m by unfold width;omega,
      e.repeats _ _ 3 (by decide)]
    exact f
  rw [c] at v
  rw [drive _ d,p]
  exact (show ∀ a b c d f : Bool, d≠c → (b ^^ c)≠f →
    (a ^^ (f ^^ b))=(a ^^ d) by decide) _ _ _ _ _ u v

/-- The visible pair at one site agrees, but its physical control
immediately to the east already differs. -/
theorem hidden {y : Row} (a : Loaded x false false) (c : Loaded y false true) :
    raw x 1 0=raw y 1 0 ∧ raw x 1 1=raw y 1 1 ∧
    neighbor x 1≠neighbor y 1 ∧ raw x 2 1≠raw y 2 1 := by
  have g := start a
  have f := start c
  rw [show 2=1+1 by decide,high a 1,high c 1,
    show 1=0+1 by decide,(low a 0).1,(low c 0).1,high a 0,high c 0,
    (low a 0).2,(low c 0).2,g.1,g.2.1,g.2.2,f.1,f.2.1,f.2.2]
  decide

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Window
