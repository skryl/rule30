import Rule30.RecurrentAppendRelay

/-!
The live tape can allocate another pair on every visit. At every
append location a comparison may alter either freshly stored cell.
In the ordinary orbit no changes are made.
-/
namespace Rule30.Recurrent.Append

def fetch (x : Row) (m i : Nat) : Row := fun j => x (j-19*(epoch m i:Int))

def mark (x : Row) (m i : Nat) (e v : Bool) :=
  if e then toggle x (address m i v) else x

def advanceRow (x : Row) (m i : Nat) :=
  Ruler.frame x (mult (kind m i) (kind m (i+1))*period (epoch m i))

structure Live (x : Row) (m i : Nat) (w g : Bool) : Prop where
  blank : Line.Blank x
  phase : kind m i = .add w
  active : ∃ y, Ready y (Line.signal (carries g w)) ∧ fetch x m i = Ruler.frame y (stop w)

theorem start_live (ps : List Dual.Command) (a b : Bool) (i : Nat) {w : Bool}
    (k : kind ps.length i = .add w) :
    Live (panel ps a b i) ps.length i w (word ps a b) := by
  refine ⟨blank _ _ _ _,k,stage ps a b i,ready _ _ _ _ k,?_⟩
  funext j
  rw [fetch,panel,stamp,k,frame_right]
  rfl

variable {x : Row} {m i : Nat} {w g : Bool}

theorem slot_distinct (a : Kind) (v u : Bool) : slotAt a v = slotAt a u ↔ v=u := by
  cases a with
  | loaded => decide +revert +kernel
  | add b => decide +revert +kernel

theorem same_slot (m i : Nat) (v u : Bool) :
    address m i v = address m i u ↔ v=u := by
  rw [address,address,← slot_distinct (kind m i) v u]
  omega

theorem mark_blank (h : Line.Blank x) (m i : Nat) (e v : Bool) :
    Line.Blank (mark x m i e v) := by
  cases e with
  | false => exact h
  | true =>
    have a := slots (kind m i) v
    intro j hj
    rw [mark,if_pos rfl,toggle,if_neg (by unfold address;omega)]
    exact h j hj

theorem read_mark (x : Row) (m i : Nat) (e v u : Bool) :
    mark x m i e v (address m i u) =
      (x (address m i u) ^^ (e && decide (u=v))) := by
  cases e <;> simp [mark,toggle,same_slot]
  by_cases q : u=v <;> simp [q]

theorem earlier_mark (x : Row) (m i : Nat) (e v : Bool) {j : Nat} (lt : j < i) (u : Bool) :
    mark x m i e v (address m j u) = x (address m j u) := by
  have a := separated m lt u v
  cases e <;> simp [mark,toggle,show address m j u ≠ address m i v by omega]

theorem keep (h : Line.Blank x) (m i j : Nat) (le : j ≤ i) (u : Bool) :
    advanceRow x m i (address m j u) = x (address m j u) := by
  have a := slots (kind m j) u
  have b := distance m le
  exact fixed h _ _ _ (by unfold address;omega)

theorem place (x : Row) {m i : Nat} {w : Bool} (k : kind m i = .add w) :
    fetch (advanceRow x m i) m (i+1) =
    Ruler.frame (restore (fetch x m i) w true (gap (.add w) (.add (!w)) (epoch m i)))
      (stop (!w)) := by
  let d := gap (.add w) (.add (!w)) (epoch m i)
  have room : 128 ≤ d := by unfold d gap;omega
  have p := sync (.add w) (.add (!w)) (epoch m i)
  change 13*d+stop (!w) = stop w+mult (.add w) (.add (!w))*period (epoch m i) at p
  have h := ticks (.add w)
  change stop w ≤ 1139 at h
  funext j
  unfold restore fetch
  rw [advanceRow,Line.translated_right,← Ruler.add,
     Line.translated_right,epoch,k,step k]
  rw [show 13*d-testTime w true+stop (!w) =
      mult (.add w) (.add (!w))*period (epoch m i) by
      rw [show testTime w true=stop w by rfl];omega]
  congr 1
  omega

theorem mark_here (x : Row) {m i : Nat} {w : Bool} (k : kind m i = .add w) (v : Bool) :
    fetch (mark x m i true v) m i = toggle (fetch x m i) (slot w v) := by
  funext j
  rw [fetch,mark,if_pos rfl,toggle,address,k,slotAt,toggle,fetch]
  split <;> split <;> first | rfl | omega

theorem original (y : Row) (w : Bool) (d : Nat) (room : 128 ≤ d) :
    restore (Ruler.frame y (stop w)) w true d = frame y d := by
  have h : stop w ≤ 1139 := ticks (.add w)
  funext j
  rw [restore,← Ruler.add,show testTime w true=stop w by rfl,
    show stop w+(13*d-stop w)=13*d by omega,Ruler.frame,frame]
  congr 1
  omega

theorem Live.output (r : Live x m i w g) :
    pair x m i = result w (carries g w) := by
  obtain ⟨y,h,u⟩ := r.active
  have a := second_visit h w
  rw [← u] at a
  rw [pair,address,address,r.phase]
  exact a

theorem Live.step (r : Live x m i w g) (e v : Bool) :
    Live (advanceRow (mark x m i e v) m i) m (i+1) (!w) (g ^^ (e && !v)) := by
  let d := gap (.add w) (.add (!w)) (epoch m i)
  have room : 128 ≤ d := by unfold d gap;omega
  have off : d%8=4 := after _ _
  obtain ⟨y,h,u⟩ := r.active
  refine ⟨(mark_blank r.blank m i e v).future _,Append.step r.phase,restore (fetch (mark x m i e v) m i) w true d,?_,place _ r.phase⟩
  cases e
  · rw [mark,if_neg (by decide : ¬false=true),u,original _ _ _ room,Bool.false_and,
      Bool.xor_false,next_carries]
    exact send h d off
  · rw [mark_here _ r.phase,u,
      show toggle (Ruler.frame y (stop w)) (slot w v) = testRow y w true v by rfl,
      Bool.true_and,show carries (g ^^ !v) (!w) = !(carries g w ^^ !v) by cases g <;> cases w <;> cases v <;> rfl]
    exact handoff h _ _ _ d room off

end Rule30.Recurrent.Append
