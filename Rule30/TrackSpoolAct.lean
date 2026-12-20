import Rule30.TrackSpoolDevice

/-! Lift the single-site comparison to any selected lane of the
actual delimited run. Both complete successor tapes of that lane
follow the requested value, with no further changes to the CA. -/
namespace Rule30.TrackSpool.Depth
open Front DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1200000

def Together (x r : Row) (z : Int) (d t : Nat) :=
  ∀ i : Int,z-↑(radius d)+↑t≤i → i+↑t≤z+↑(radius d) → x i=r i

variable {x r : Row} {z : Int} {d t k n : Nat} {a b y : Bool}

theorem togetherAfter (g : Together x r z d t) (u : Nat) :
    Together (run x u) (run r u) z d (t+u) := by
  have h (i : Int) (l : z-↑(radius d)+↑t-1<i) (p : i≤z+↑(radius d)-↑t) :=
    g i (by omega) (by omega)
  intro i l p
  exact Lanes.inside h _ _ (by omega) (by omega)

theorem togetherWrite (g : Together x r z d t) (n : Nat) (a : Bool) :
    Together (pulse z n x a) (pulse z n r a) z d t := by
  intro i l p
  rw [pulse,pulse,Window.setAt,Window.setAt,g i l p]

theorem exposure (g : Together x r z d (clock d k y)) (l : k≤d+1)
    (i : Int) (v : Front.base z (boundary (live d k) y)-↑(depth (boundary (live d k) y))≤i)
    (w : i≤Front.base z (boundary (live d k) y)+1000*↑(live d k)+5) :
    x i=r i := by
  have m := sizeBound d k l
  have h := timeBound d k l y
  apply g
  all_goals
    unfold radius clock
    unfold Front.base at v w
    unfold date stamp at h ⊢
    unfold stamp depth at v
    unfold stamp at w
    omega

theorem propagate (g : Together x r z d (clock d k y)) (l : k≤d+1)
    (s : Shows r z (live d k) (cold d k) y b) :
    Shows x z (live d k) (cold d k) y b := by
  have p := (sizes d k).2.2
  have f := exposure g l
  constructor
  · rw [f _ (by unfold phaseAt;omega) (by unfold phaseAt;omega)]
    exact s.phase
  · intro i a r q
    rw [f _ (by unfold zero;omega) (by unfold zero;omega)]
    exact s.pads i a r q
  · intro i a r q
    have v := Front.compare (brightFits a q)
    rw [f _ (by unfold bright site;omega) (by unfold bright site;omega)]
    exact s.active i a r q
  intro i a
  have v := Front.compare (darkFits (y:=y) (show i<2*live d k by omega))
  rw [f _ (by unfold dark site;omega) (by unfold dark site;omega)]
  exact s.cold i a

theorem pairDates (d k : Nat) :
    clock d (k+1) false=clock d k true+hold (boundary (live d k) true) := by
  rw [clock,twice]
  exact elapsed (sizes _ _).1

def action (x : Row) (z : Int) (d k : Nat) (a : Bool) :=
  send (run x (clock d k false)) z (live d k) a

theorem physical (g : near x d z b) (l : k≤d) (a : Bool) :
    Shows (action x z d k a) z (live d k) (cold d k) true a ∧
    Shows (arrive (action x z d k a) (live d k)) z (live d (k+1)) (cold d (k+1)) false a := by
  let n := live d k
  let start := Front.row z b (boundary n false)
  have h : 0<n := (sizes d k).1
  have w : cold d k≤2*n := by unfold n;have := (sizes d k).2.2;omega
  have m : cold d (k+1)≤n := by rw [halves d k l] at w;omega
  have e : Together x (Front.initial z b) z d 0 := by
    intro i v p
    exact g _ (by omega) (by omega)
  have f : Together (run x (clock d k false)) start z d (clock d k false) := by
    have u := togetherAfter e (clock d k false)
    rw [Nat.zero_add] at u
    exact u
  have j := togetherAfter (togetherWrite f (boundary n false) a)
    (date n true-date n false)
  have u : clock d k false+(date n true-date n false)=clock d k true :=
    Nat.add_sub_of_le (Nat.le_of_lt (dates h).1)
  rw [u] at j
  have j' : Together (action x z d k a) (send start z n a) z d (clock d k true) := j
  have b' : poised start z (boundary n false) b := installed _ _ _
  have out := deliver b' h w a
  refine ⟨propagate j' (by omega) out.2,?_⟩
  have y := togetherAfter j' (hold (boundary n true))
  rw [←show clock d (k+1) false=clock d k true+hold (boundary n true) from pairDates _ _] at y
  have c := (causal b' h m a).2.1
  rw [show n*2=live d (k+1) from (twice d k).symm] at c
  exact propagate y (by omega) c

theorem altered (bs : HiddenTile.Ivy.Fifo.Word) (d k i : Nat) (l : k≤d) (p : i<bs.length)
    (a : Bool) :
    let z := center d 252 i
    let mid := action ((encoding d).row bs) z d k a
    let child := arrive mid (live d k)
    projected mid z (live d k) (cold d k) true=
      (⟨Weave.slot true,Lanes.text true true (piece d k a)⟩ : Window.Config) ∧
    projected child z (live d (k+1)) (cold d (k+1)) false=
      Code.pass (projected mid z (live d k) (cold d k) true) := by
  have g := safe d 252 bs i bs[i] (List.getElem?_eq_getElem p)
  have q := physical g l a
  rw [installedCode]
  dsimp only
  rw [projection q.1,projection q.2,twice,halves _ _ l,letterPass]
  exact ⟨by rw [piece,halves d k l],rfl⟩

end Rule30.TrackSpool.Depth
