import Rule30.QuickPanel
import Rule30.Stream

/-!
Compile a single request on a fixed alternating left tail. Its patch
is constructed from the date alone. After the read, the first cell
of the detector stays high and prevents every later report.
-/
namespace Rule30.Quick.Priority.Timed

def ticks (n : Nat) :=
  List.ofFn fun i : Fin (date n+1) =>
    if i.val<date n then Watched.wall i.val (-7) else false

def common := wire (flags [true])
def patch (n : Nat) : Row := fun i =>
  Stream.prescribe (ticks n) (fun j => common (j-7)) (i+7)

def attach (n : Nat) (f : Nat → Bool) : Row := fun i =>
  if i≤ -7 then patch n i else wire f i

theorem length (n : Nat) : (ticks n).length=date n+1 := by simp only [ticks,List.length_ofFn]

theorem left (n : Nat) (i : Int) (hi : i≤ -7-4*((date n:Int)+1)) :
    patch n i=decide ((i+7)%2=0) := by
  rw [patch,Stream.prescribe_left _ _ _ (by rw [length];omega)]

theorem right (n : Nat) (i : Int) (hi : -7<i) : patch n i=common i := by
  rw [patch,Stream.prescribe_right _ _ _ (by omega),Int.add_sub_cancel]

private theorem offset (x : Row) (t : Nat) (i : Int) :
    run (fun j => x (j+7)) t i=run x t (i+7) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih,
      show i-1+7=i+7-1 by omega,show i+1+7=i+7+1 by omega]

theorem boundary (n t : Nat) :
    run (patch n) t (-7)=
      if t<date n then Watched.wall t (-7) else if t=date n then false else true := by
  unfold patch
  rw [offset,show (-7:Int)+7=0 by decide,Stream.prescribe_trace]
  by_cases a : t<date n+1
  · rw [List.getElem?_eq_getElem (by rw [length];omega)]
    simp only [ticks,List.getElem_ofFn,Option.getD_some]
    split <;> first | rfl | rw [if_pos (by omega)]
  rw [List.getElem?_eq_none (by rw [length];omega),if_neg (by omega),if_neg (by omega)];rfl

private theorem advance {x y : Row} {t : Nat} (a : ∀ i : Int, -7<i → run x t i=run y t i)
    (e : run x t (-7)=run y t (-7)) : ∀ i : Int, -7<i → run x (t+1) i=run y (t+1) i := by
  intro i hi
  have q : run x t (i-1)=run y t (i-1) := by
    by_cases u : i-1= -7
    · rw [u,e]
    exact a _ (by omega)
  rw [run,run,step,step,q,a _ hi,a _ (by omega)]

private theorem normal (n t : Nat) (ht : t≤date n) :
    ∀ i : Int, -7<i → run (patch n) t i=run common t i := by
  induction t with
  | zero => exact right n
  | succ t ih =>
    apply advance (ih (by omega))
    have h : First (flags [true]) 0 := ⟨rfl,by omega⟩
    rw [boundary,if_pos (by omega),common,h.background _ _ (by omega)]

variable {f : Nat → Bool}

theorem intact (h : First f 0) (n t : Nat) :
    (∀ i : Int, i≤ -7 → run (attach n f) t i=run (patch n) t i) ∧
    (t≤date n → ∀ i : Int, -7<i → run (attach n f) t i=run (wire f) t i) := by
  induction t with
  | zero =>
    exact ⟨fun _ hi => if_pos hi,fun _ _ hi => if_neg (by omega)⟩
  | succ t ih =>
    constructor
    · intro i hi
      rw [run,run,step,step,ih.1 _ (by omega),ih.1 _ hi]
      by_cases lt : i< -7
      · rw [ih.1 _ (by omega)]
      rw [show i= -7 by omega]
      by_cases ht : t≤date n
      · have a : First (flags [true]) 0 := ⟨rfl,by omega⟩
        rw [ih.2 ht _ (by omega),normal n t ht (-7+1) (by omega),common,
          h.background _ _ (by omega),a.background _ _ (by omega)]
      rw [boundary,if_neg (by omega),if_neg (by omega)]
      simp [localRule]
    intro ht
    apply advance (ih.2 (by omega))
    rw [ih.1 _ (by decide),boundary,if_pos (by omega),h.background _ _ (by omega)]

theorem only (h : First f 0) (n t : Nat) : watch.fires (run (attach n f) t) ↔ t=date n := by
  rw [watch_iff,(intact h n t).1 _ (by decide),boundary]
  by_cases ht : t≤date n
  · rw [(intact h n t).2 ht _ (by decide)]
    by_cases a : t=date n
    · subst t
      rw [if_neg (by omega),if_pos rfl,h.background _ _ (by omega),Watched.wall,
        show date n%4=3 by unfold date;omega]
      exact iff_of_true ⟨rfl,rfl⟩ rfl
    rw [if_pos (by omega),←h.background t _ (by omega),←watch_iff]
    exact iff_of_false (fun p => h.wait ⟨_,p⟩) a
  rw [if_neg (by omega),if_neg (by omega)]
  simp [show t≠date n by omega]

theorem read (h : First f 0) (n t : Nat) (b : Bool) :
    (answer b).fires (run (attach n f) t) ↔ t=date n ∧ run (wire f) (date n) 9=b := by
  constructor
  · intro p
    have a := (only h n t).mp (detected p)
    subst t
    have v := ((answer_iff _ _).mp p).2.2
    rw [(intact h n _).2 (Nat.le_refl _) _ (by omega)] at v
    exact ⟨rfl,v⟩
  rintro ⟨rfl,v⟩
  have w := ((watch_iff _).mp ((only h n _).mpr rfl)).1
  have r := (intact h n _).2 (Nat.le_refl _)
  refine (answer_iff _ _).mpr ⟨w,?_,(r 9 (by decide)).trans v⟩
  intro i
  rw [r _ (by omega),show date n=21+(8*n+6) by unfold date;omega,
    show (-6:Int)+↑i.val=↑(site 0)+(↑i.val-14) by change _=(8:Int)+_;omega,
    h.left _ _ (by omega),show (8*n+6)%8=6 by omega,
    show (-(↑i.val-14):Int).toNat=14-i.val by omega]

theorem result (h : First f 0) (n : Nat) (b : Bool) :
    (answer b).eventually (attach n f) ↔ run (wire f) (date n) 9=b :=
  ⟨fun ⟨t,p⟩ => ((read h n t b).mp p).2,fun q => ⟨_,(read h n _ b).mpr ⟨rfl,q⟩⟩⟩

theorem yes (h : First f 0) (n : Nat) :
    (answer true).eventually (attach n f) ↔ (lamp 0).fires (run (wire f) (date n)) := by
  have a := h.late (8*n+6)
  rw [show 21+(8*n+6)=date n by unfold date;omega,show (8*n+6)%8=6 by omega] at a
  rw [result h,a]
  exact ⟨fun e => ⟨rfl,e⟩,And.right⟩

end Rule30.Quick.Priority.Timed
