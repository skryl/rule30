import Rule30.WatchDrive

/-!
A second invariant for the four-tick pass. The mode at site five
selects the toggling data bit at either site two or site nine.
-/
namespace Rule30.Watched.Control.Store.Banks

def deep : List Nat :=
  [13618,21042,79154,86578,152114,210226,217650,283186,341298,348722,
   472370,479794,537906,545330,603442,610866,676402,734514,741938,
   774706,807474,865586,873010,996658,1004082,1036850]

def roots (m : Bool) := if m then deep else zone.map (· <<< 1)
def width (m : Bool) := if m then 20 else 13

theorem lower (m : Bool) : 13≤width m ∧ width m≤20 := by cases m <;> decide

/-- The deep lane uses the complementary signal at command boundaries. -/
def payload (m : Bool) (x : Nat) := if m then !x.testBit 8 else x.testBit 1

structure Tagged (x : Nat) (m q : Bool) : Prop where
  ok : x%2^(width m)∈roots m
  bit : payload m x=q

variable {x y : Nat} {m q : Bool}

theorem match_payload {n : Nat} (h : Match x y n) (l : 9≤n) (m : Bool) :
    payload m x=payload m y := by
  unfold payload
  rw [h 8 (by omega),h 1 (by omega)]

theorem Tagged.of_match (h : Tagged y m q) {n : Nat} (b : Match x y n)
    (e : width m≤n) : Tagged x m q := by
  have l := lower m
  exact ⟨by rw [Match.clip (n:=width m) (fun i hi => b i (by omega))];exact h.ok,
    (match_payload b (by omega) m).trans h.bit⟩

set_option maxHeartbeats 3000000 in
private theorem table : ∀ a : Bool, ∀ i∈roots a, i.testBit 0=false ∧ i.testBit 4=a ∧
    (tick false i).testBit 6=a ∧
    (tick false i).testBit 2=(a || !payload a i) ∧
    (tick false i).testBit 7=(!a || !payload a i) ∧
    ∀ k : Fin 16, let y := act 3 (i+2^(width a)*k.val)
                  y%2^(width a)∈roots a ∧ payload a y=(!payload a i) := by decide +kernel

theorem Tagged.signals (h : Tagged x m q) :
    x.testBit 0=false ∧ x.testBit 4=m ∧
    (tick false x).testBit 6=m ∧
    (tick false x).testBit 2=(m || !q) ∧
    (tick false x).testBit 7=(!m || !q) := by
  obtain ⟨a,b,c,d,e,_⟩ := table m _ h.ok
  have l := lower m
  have p := initial x (width m)
  have u := (match_payload p (by omega) m).symm.trans h.bit
  rw [u] at d e
  have t : Match (tick false x) (tick false (x%2^(width m))) 8 :=
    Match.tick (fun i hi => p i (by omega)) _
  exact ⟨(p 0 (by omega)).trans a,(p 4 (by omega)).trans b,(t 6 (by decide)).trans c,
    (t 2 (by decide)).trans d,(t 7 (by decide)).trans e⟩

theorem Tagged.step (h : Tagged x m q) : Tagged (act 3 x) m (!q) := by
  have l := lower m
  have t := (table m _ h.ok).2.2.2.2.2 ⟨(x/2^(width m))%16,by omega⟩
  have e : x%2^(width m)+2^(width m)*((x/2^(width m))%16)=x%2^(width m+3+1) := by
    cases m <;> simp [width] <;> omega
  change let y := act 3 (x%2^(width m)+2^(width m)*((x/2^(width m))%16))
         y%2^(width m)∈roots m ∧ payload m y=(!payload m (x%2^(width m))) at t
  rw [e] at t
  have a := act_match 3 (initial x (width m+3+1))
  have b := (match_payload (initial x (width m)) (by omega) m).symm.trans h.bit
  exact ⟨by rw [a.clip];exact t.1,
    by rw [match_payload a (by omega) m,t.2,b]⟩

theorem Tagged.advance (h : Tagged x m q) (cs : List Nat) :
    Gap (launch (3::cs) x) 4 (launch cs (act 3 x)) :=
  jump _ _ h.signals.1

theorem Tagged.snapshot (h : Tagged x m q) (cs : List Nat) :
    let s := launch (3::cs) x
    s 5=m ∧ run s 1 7=m ∧ run s 1 3=(m || !q) ∧ run s 1 8=(!m || !q) := by
  obtain ⟨a,b,c,d,e⟩ := h.signals
  let p := tape (true::true::true::plan cs)
  have u : run (launch (3::cs) x) 1=build p (tick false x) :=
    (Gap.single p false x (fun _ => a)).eq
  dsimp only
  rw [u]
  exact ⟨(right (tape (plan (3::cs))) _ 4).trans b,(right p _ 6).trans c,
    (right p _ 2).trans d,(right p _ 7).trans e⟩

end Rule30.Watched.Control.Store.Banks
