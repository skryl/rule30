import Rule30.CyclicScanChoiceFull

/-! Arbitrary finite depth for generated scans. Put d empty
records in front of the real records. The active pulse must cross
these first, leaving all earlier stationary scans time to finish. -/
namespace Rule30.CyclicScan.Echo
open HiddenTile Ruler
set_option Elab.async false

abbrev Motion := Nat → Row
def install (d : Nat) (w : Input) := List.replicate d (false,false)++w
def tap (n i : Nat) := 221*n+14076*i+486
def startAt (h : Int) (d : Nat) := h-14076*↑d
def station (h : Int) (d o : Nat) := startAt h d+14076*↑o+2
def rayAt (h : Int) (n d i : Nat) := startAt h d-↑(tap n i)
def arrival (n o i : Nat) := tap n (o+i)+2
def fresh (n o : Nat) := 221*n+14076*o+471
def limit (n i : Nat) := tap n i+940
def floorAt (n o : Nat) := 221*n+14076*o+100

def Protected (y : Motion) (h : Int) (p : Input) :=
  ∀ t j, Gate.lip p.length+147≤j → y t (j+h+2+↑t)=frame (raw p) t j

def Record (y : Motion) (j : Int) (s : Nat) (p : Pair) :=
  ∀ t q, t≤s → t%17=q%17 →
    Strip (y t) (j+↑t-250) 828 (stamp p.1 q) ∧
    Strip (y t) (j+↑t-1078) 828 (stamp p.2 q)

def Bank (y : Motion) (h : Int) (d : Nat) (w : Input) :=
  let n := d+w.length
  ∀ u p v, w=u++p::v →
    Record y (rayAt h n d u.length) (limit n (d+u.length)) p

theorem simple (p : Input) : Protected (run (board p)) (-2) p := by
  intro t j z
  rw [show j+ -2+2+↑t=j+↑t by omega]
  exact upper p t j (by unfold Gate.lip Gate.write Gate.stage port deadline at *;omega)

theorem canal (p : Input) (r : Nat) (b : Bool) :
    Protected (Choice.stream r b p) (Choice.headAt r p.length) p := by
  intro t j h
  have e := CyclicScan.Canal.above p (Choice.portAt (Choice.links r p.length))
    (Choice.target (Choice.links r p.length) b)
    t (j+Choice.headAt r p.length+2) (by unfold Choice.headAt;omega)
  rw [show j+Choice.headAt r p.length+2+147-Choice.portAt (Choice.links r p.length)=j by
    unfold Choice.headAt;omega] at e
  exact e

theorem install.size (d : Nat) (w : Input) : (install d w).length=d+w.length := by
  simp [install]

theorem install.count (d : Nat) (w : Input) : high (install d w)=high w := by
  simp [high,install,List.map_replicate,List.count_append,List.count_replicate]

variable {y : Motion} {h : Int} {d : Nat} {w : Input}

theorem Protected.piece (z : Protected y h w) (u v : Input) (p : Pair)
    (e : w=u++p::v) : Record y (h-↑(tap w.length u.length)) (limit w.length u.length) p := by
  subst w
  intro t q l f
  have k : t<entry (u++p::v).length u := by
    unfold limit tap entry at *
    simp only [List.length_append,List.length_cons] at *
    omega
  obtain ⟨a,b⟩ := two (waiting u (p::v) t k) f
  have bound : Gate.lip (u++p::v).length+147≤east (u++p::v).length u.length-1656 := by
    unfold Gate.lip Gate.write Gate.stage east
    simp only [List.length_append,List.length_cons];omega
  constructor <;> intro i hi
  · rw [show h-↑(tap (u++p::v).length u.length)+↑t-250+↑i=
      (east (u++p::v).length u.length-828+↑i)+h+2+↑t by unfold east tap;omega,
      z _ _ (by omega)]
    exact a i hi
  rw [show h-↑(tap (u++p::v).length u.length)+↑t-1078+↑i=
    (east (u++p::v).length u.length-1656+↑i)+h+2+↑t by unfold east tap;omega,
    z _ _ (by omega)]
  exact b i hi

theorem Protected.ready (z : Protected y h (install d w)) : Bank y h d w := by
  intro u p v e
  have f := z.piece (List.replicate d (false,false)++u) v p (by
    rw [install,e,List.append_assoc])
  rw [install.size,List.length_append,List.length_replicate,
    show h-↑(tap (d+w.length) (d+u.length))=rayAt h (d+w.length) d u.length by
      unfold rayAt startAt tap;omega] at f
  exact f

theorem location (h : Int) (n d o i : Nat) :
    rayAt h n d i+↑(arrival n o i)=station h d o := by
  unfold rayAt arrival tap station;omega

end Rule30.CyclicScan.Echo
