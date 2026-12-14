import Rule30.QuickLibrarySteerBack
import Rule30.QuickLibrarySteerGate
import Rule30.Front

/-!
A finite input turns the moving marker around after any number of
rightward increments. Before the turn, the approaching command leaves
the marker and its entire upper exterior untouched. At contact only the
direction cell differs from the uninterrupted trip.
-/
namespace Rule30.Quick.Seven.Library.Steer.Turn
open Packet

def goal (x : Row) (j : Int) (k : Nat) (turn : Bool) : Row := fun i =>
  if i=j+↑k+1 then !turn else run x (11*k) i

/-- An initial row, with no changes made during evolution. -/
def send (x : Row) (j : Int) (k : Nat) (turn : Bool) :=
  Back.repair x (11*k) (j+↑k+1) (goal x j k turn)

variable {x : Row} {j : Int} {k : Nat} {turn : Bool}

private theorem upper (x : Row) (j : Int) (k : Nat) (turn : Bool) :
    ∀ i>j+↑k+1, goal x j k turn i=run x (11*k) i := by
  intro i hi
  rw [goal,if_neg (by omega)]

theorem arrived (x : Row) (j : Int) (k : Nat) (turn : Bool) :
    run (send x j k turn) (11*k)=goal x j k turn :=
  (Back.restore (upper x j k turn)).1

theorem ahead {t : Nat} (lt : t≤11*k) {i : Int} (hi : j+1-10*↑k+↑t<i) :
    run (send x j k turn) t i=run x t i :=
  (Back.restore (upper x j k turn)).2 t lt i (by omega)

private theorem passed (h : Present x j true) (k : Nat) :
    Present (run x (11*k)) (j+↑k) true := by
  simpa [dur,move] using h.repeat k

theorem contact (h : Present x j true) (k : Nat) (turn : Bool) :
    Present (run (send x j k turn) (11*k)) (j+↑k) (!turn) := by
  rw [arrived]
  have a := passed h k
  constructor
  · intro i lt
    rw [goal,if_neg (by omega),a.below _ lt]
  intro i hi
  rw [goal]
  by_cases one : i=1
  · subst i
    rw [if_pos (by omega)]
    cases turn <;> decide
  rw [if_neg (by omega),←a.window i (by cases turn <;> simp [width] at hi ⊢ <;> omega)]
  cases turn
  · rfl
  have same : ∀ n : Fin 4, n.val≠1 →
      (body false).testBit n.val=(body true).testBit n.val := by decide
  exact same ⟨i,hi⟩ one

theorem unchanged (h : Present x j true) (k : Nat) : send x j k false=x := by
  apply Classical.byContradiction
  intro neq
  have top : ∀ i>j+1-10*↑k, send x j k false i=x i :=
    fun _ _ => ahead (t:=0) (by omega) (by omega)
  obtain ⟨i,d⟩ := exists_rightmost neq top
  have diff := (d.after (11*k)).1
  rw [arrived,goal] at diff
  split at diff
  · rename_i e
    rw [e,(passed h k).read.2] at diff
    exact diff rfl
  · exact diff rfl

/-- The direction change is transmitted from a specific initial site.
The command can include compensating cells farther left. -/
theorem signal (h : Present x j true) {t : Nat} (lt : t≤11*k) :
    Rightmost (run (send x j k true) t) (run x t) (j+1-10*↑k+↑t) := by
  refine ⟨?_,fun _ l => ahead lt l⟩
  intro same
  have eq : run (run (send x j k true) t) (11*k-t) (j+↑k+1)=
      run (run x t) (11*k-t) (j+↑k+1) := by
    apply light_cone
    intro i lo _
    by_cases last : i=j+1-10*↑k+↑t
    · rw [last];exact same
    exact ahead lt (by omega)
  rw [←run_add,←run_add,Nat.add_sub_of_le lt,arrived,goal,if_pos rfl,
    (passed h k).read.2] at eq
  contradiction

/-- Each earlier rightward step is visible on the same orbit. -/
theorem outward (h : Present x j true) (turn : Bool) {m : Nat} (lt : m<k) :
    let y := run (send x j k turn) (11*m)
    (∀ i≥j+↑m-8, y i=run x (11*m) i) ∧
    Has y (j+↑m) 32 (body true) ∧ y (j+↑m+1)=true := by
  have e : ∀ i≥j+↑m-8, run (send x j k turn) (11*m) i=run x (11*m) i :=
    fun _ _ => ahead (by omega) (by omega)
  have a := passed h m
  refine ⟨e,?_,(e _ (by omega)).trans a.read.2⟩
  intro i hi
  exact (a.window i hi).trans (e _ (by omega)).symm

theorem exterior (h : Present x j true) (turn : Bool) (k : Nat) :
    (∀ i<j-461*↑k, send x j k turn i=wall j i) ∧
    ∀ i>j+1-10*↑k, send x j k turn i=x i := by
  have bg : ∀ i<j+↑k, goal x j k turn i=wall (j+↑k) i := by
    intro i lt
    rw [goal,if_neg (by omega),(passed h k).below i lt]
  constructor
  · intro i lt
    have a := Back.lower (upper x j k turn) bg i (by omega)
    rw [send,a,wall,wall,base,base]
    congr 2
    omega
  intro i lt
  exact ahead (t:=0) (by omega) (by omega)

def seed (j : Int) : Row := fun i =>
  if i<j then wall j i else (body true).testBit (i-j).toNat

theorem starts (j : Int) : Present (seed j) j true := by
  constructor
  · intro i hi;rw [seed,if_pos hi]
  intro i _
  rw [seed,if_neg (by omega),show (j+↑i-j).toNat=i by omega]

/-- Leave the station to the left of the command throughout preparation. -/
def start (k : Nat) : Int := 474*↑k+19
def initial (k : Nat) (turn : Bool) := send (seed (start k)) (start k) k turn

theorem quiet (k : Nat) (turn : Bool) :
    ∀ t<11*k, ¬ alarm.fires (run (initial k turn) t) := by
  intro t lt
  apply blank (s:=start k+25*↑t)
  intro i hi
  rw [←run_wall]
  exact light_cone (fun z _ _ => (exterior (starts (start k)) turn k).1 z
    (by unfold start;omega))

theorem returns (k : Nat) : First (initial k true) (11*k+65*(25*k+1)) := by
  apply First.later (quiet k true)
  have h := contact (starts (start k)) k true
  rw [show start k+↑k=19*↑(25*k+1:Nat) by unfold start;omega] at h
  exact arrival h

theorem escapes (k t : Nat) : ¬ alarm.fires (run (initial k false) t) :=
  Quiet.later (quiet k false) (never (contact (starts (start k)) k false)
    (by unfold start;omega)) t

def encode : Encoding where
  left := ⟨List.ofFn (fun i : Fin 137 => base (-1-↑i.val)),by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start w := start w.tail.length-548*↑w.tail.length
  data w :=
    let k := w.tail.length
    List.ofFn (fun i : Fin (548*k+32) =>
      initial k (w.headD false) (start k-548*↑k+↑i.val))

theorem encoded (w : List Bool) : encode.row w=initial w.tail.length (w.headD false) := by
  let k := w.tail.length
  let s := start k-548*↑k
  have tails := exterior (starts (start k)) (w.headD false) k
  funext i
  rw [Encoding.row]
  by_cases lo : i<s
  · rw [if_pos (show i<encode.start w from lo)]
    change _=send (seed (start k)) (start k) k (w.headD false) i
    rw [tails.1 _ (by unfold s at lo;omega),Period.read]
    simp only [encode,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,wall,base]
    unfold s at lo
    unfold k at lo ⊢
    congr 2
    omega
  rw [if_neg (show ¬i<encode.start w from lo)]
  simp only [encode,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · congr 1
    unfold s k at lo
    omega
  · rename_i high
    change _=send (seed (start k)) (start k) k (w.headD false) i
    have far : start k+32≤i := by unfold k;omega
    rw [tails.2 i (by omega),seed,if_neg (by omega)]
    have a : (body true).testBit (i-start k).toNat=false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : body true<2^32)
        (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))
    rw [a]
    simp [Period.read]

theorem detector (turn : Bool) (w : List Bool) :
    alarm.eventually (encode.row (turn::w)) ↔ turn=true := by
  rw [encoded]
  cases turn
  · exact ⟨fun ⟨t,h⟩ => False.elim (escapes w.length t h),fun h => by contradiction⟩
  · exact ⟨fun _ => rfl,fun _ => ⟨_,(returns w.length).1⟩⟩

end Rule30.Quick.Seven.Library.Steer.Turn
