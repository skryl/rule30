import Rule30.DoubleTapeQuadWatchGap

/-!
One fixed contiguous stationary pattern recognizes any selected
four-state table entered at zero. The launch leaves all four
outcomes available for later operations.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Watch
open Ruler Routing.Op
set_option Elab.async false


def word (f : Map) (j : Int) :=
  if j< -2 then (table f).make blank (j+2) else (raw 0).testBit (j+2).toNat

def window (w : Row) (n : Nat) (p : 0<n) : Detector :=
  ⟨-↑n,List.ofFn (fun i : Fin n => w (-↑n+i.val)),by simp [Nat.ne_of_gt p]⟩

def alarm (f : Map) : Detector := window (word f) 3332 (by decide)

theorem window_iff (w x : Row) (n : Nat) (p : 0<n) :
    (window w n p).fires x ↔ ∀ j : Int, -↑n≤j → j<0 → x j=w j := by
  constructor
  · intro h j lo hi
    have v := h ⟨(j+n).toNat,by simp only [window,List.length_ofFn];omega⟩
    simp only [window,List.get_eq_getElem,List.getElem_ofFn] at v
    rwa [show -↑n+(↑(j+n).toNat:Int)=j by omega] at v
  intro h j
  have lt := j.isLt
  simp only [window,List.length_ofFn] at lt
  simp only [window,List.get_eq_getElem,List.getElem_ofFn]
  exact h _ (by omega) (by omega)

variable {x y : Row} {q r : State} {f g : Map} {t : Nat}

theorem Mark.unique (a : Mark x f) (b : Mark x g) : f=g := by
  funext s
  let z := fun j : Int => if j< -2 then x j else seed s j
  have m : Mode z s := (seed_ready s).copy (fun _ hi => if_neg (by omega))
  have zf : Mark z f := by
    intro i lo hi
    rw [shift,show z (i+ -2)=x (i+ -2) by exact if_pos (by omega)]
    exact a i lo hi
  have zg : Mark z g := by
    intro i lo hi
    rw [shift,show z (i+ -2)=x (i+ -2) by exact if_pos (by omega)]
    exact b i lo hi
  exact (Site.unique ⟨zf,m⟩ ⟨zg,m⟩).2

theorem fires : (alarm f).fires x ↔ Site x f 0 := by
  rw [alarm,window_iff]
  constructor
  · intro e
    have z : Fits x (-2) 2 (raw 0) := by
      intro i hi
      rw [e _ (by omega) (by omega),word,if_neg (by omega),
        show (-2+↑i+2:Int).toNat=i by omega]
    refine ⟨?_,z,?_⟩
    case refine_2 => rw [show age 0=0 by rfl,Ruler.origin];exact z
    intro j lo hi
    rw [shift,e _ (by omega) (by omega),word,if_pos (by omega),
      show j+ -2+2=j by omega]
  rintro ⟨a,b⟩ j lo hi
  unfold word
  split
  · have e := a (j+2) (by omega) (by omega)
    rwa [shift,show j+2+ -2=j by omega] at e
  have e := b.now (j+2).toNat (by change _<2;omega)
  rwa [show (-2:Int)+↑(j+2).toNat=j by omega] at e

theorem Site.detect (a : Site x g q) (f : Map) :
    (alarm f).fires x ↔ g=f ∧ q=0 := by
  rw [fires]
  exact ⟨fun b => ⟨a.1.unique b.1,(a.unique b).1⟩,by rintro ⟨rfl,rfl⟩;exact a⟩

theorem Site.exact {z : Map} (a : Site x g q) (b : Site (run x 3330) z r)
    (f : Map) (l : t<3330) :
    (alarm f).fires (run x t) ↔ t=0 ∧ g=f ∧ q=0 := by
  by_cases e : t=0
  · subst t
    simp only [run,a.detect,true_and]
  refine iff_of_false ?_ (fun p => e p.1)
  intro p
  have c := fires.mp p
  by_cases s : t≤1745
  · exact e (a.gap c s)
  have h : Site (run (run x t) (3330-t)) z r := by
    have u := congrArg (fun k => Site (run x k) z r) (show 3330=t+(3330-t) by omega)
    dsimp only at u
    rw [run_add x t] at u
    exact u.mp b
  have u := c.gap h (by omega)
  omega

abbrev Script := Nat → Map
def list (p : Script) : Stream := fun i => table (p i)
def row (p : Script) (s : State) := Stream.input (list p) s
def state (p : Script) (s : State) (n : Nat) := Stream.state (list p) s n

theorem step (p : Script) (s : State) (n : Nat) :
    state p s (n+1)=p n (state p s n) := by
  rw [state,Stream.state,list,table_next]
  rfl

theorem at_slot (p : Script) (s : State) (n : Nat) :
    Site (run (row p s) (3330*n)) (p n) (state p s n) := by
  have e (i : Nat) : Stream.clock (list p) i=3330*i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Stream.clock,ih,Nat.mul_succ];rfl
  have a := (Stream.execute (list p) s n).1
  rw [e] at a
  exact site a.prepared a.2

theorem all_ticks (p : Script) (s : State) (f : Map) (t : Nat) :
    (alarm f).fires (run (row p s) t) ↔
      ∃ n,t=3330*n ∧ p n=f ∧ state p s n=0 := by
  constructor
  · intro y
    have b := at_slot p s (t/3330+1)
    rw [Nat.mul_succ,run_add] at b
    have v := (at_slot p s (t/3330)).exact b f (by omega : t%3330<3330)
    rw [←run_add,Nat.div_add_mod] at v
    obtain ⟨k,g⟩ := v.mp y
    exact ⟨_,by omega,g⟩
  rintro ⟨n,rfl,l,z⟩
  exact ((at_slot p s n).detect _).mpr ⟨l,z⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Watch
