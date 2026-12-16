import Rule30.QueueDialSweepVeto

/-! A real rank carrying the generated low is decisive strictly after the live read and before exhaustion. Nothing in the installer locates it. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sweep
open Pulse (Word)
open Fast (Clock Top)
open Ruler (frame)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Pad (program first second)
open QueueVeto
open QueueVeto.Frontier (train crown ref pin ready rank power command pulse reach half data)
open QueueVeto.Parity (bit odd total)
open CyclicScan
open HiddenTile
set_option maxRecDepth 4096


open Frontier (flight cut)
open Strike (pick)
variable (w : Word) (b : Bool)

theorem lost (u : Nat) (r : Int) (v : u≤flight w.length) (s : r=tip u ∨ r=tip u+1)
    (h : Parity.bit w b=false) (t : Nat) : ¬hit (test w b u r t) 0 := by
  have m := time w u v
  by_cases g : t<tickAt w.length u
  · rw [test,if_pos g]
    obtain ⟨_,_,_,a⟩ := Copper.clean (atHub w b).1 (safe _)
    rw [center] at a
    exact a _ (by omega)
  obtain ⟨a,e⟩ := receiver w b u r v s h
  rw [test,if_neg g]
  by_cases q : t<contact w.length
  · obtain ⟨_,_,_,z⟩ := Copper.clean a.1 (by unfold links;omega : lag w.length u<links w.length)
    rw [center] at z
    exact z _ (by omega)
  rw [show t-tickAt w.length u=lag w.length u+(t-contact w.length) by omega,run_add,←center w.length]
  exact (a.block e).1 _ _

def delay := Frontier.reach (Frontier.pin w b)
def crossed := tickAt w.length (delay w b)
def finish := Frontier.Uniform.instant w b (Frontier.rank w.length)

theorem passes : delay w b≤flight w.length ∧
    (Frontier.pin w b=tip (delay w b) ∨ Frontier.pin w b=tip (delay w b)+1) := by
  have p := Frontier.bounded w b
  have := Frontier.west w b
  refine ⟨by unfold delay flight;omega,?_⟩
  unfold tip delay Frontier.reach
  omega

theorem stop (h : Parity.bit w b=false) :
    Frontier.Uniform.instant w b (Frontier.command w.length)=pick w.length ∧
    finish w b=pick w.length+3*Frontier.power w.length := by
  have e := Strike.date w b
  rw [h,if_neg (by decide),Nat.add_zero] at e
  refine ⟨e,?_⟩
  have v := (Frontier.Uniform.priced w b (Frontier.command w.length+1) (Or.inr (by omega))).2.1
  change Frontier.Uniform.epoch w.length+finish w b=age _ (Frontier.current w b _).tape at v
  rw [show (Frontier.current w b (Frontier.command w.length+1)).tape=[] from Frontier.drain w b h,
    age,Nat.pow_succ',←Frontier.power,show Binary.body []=0 from rfl] at v
  have := Strike.priced w.length
  omega

theorem window (h : Parity.bit w b=false) :
    Frontier.Uniform.instant w b (Frontier.command w.length)<crossed w b ∧ crossed w b<finish w b ∧
    finish w b<contact w.length := by
  have u := Frontier.bounded w b
  rw [Frontier.twice] at u
  rw [(stop w b h).1,(stop w b h).2,contact,←(duration _).2]
  unfold crossed delay tickAt flight
  rw [Frontier.twice]
  omega

theorem holds (h : Parity.bit w b=false) (t : Nat)
    (l : Frontier.Uniform.instant w b (Frontier.command w.length)≤t) (g : t≤crossed w b) :
    movie w b t (point w.length t ((clock w b).tap (Frontier.rank w.length)))=false := by
  rw [observe,tap]
  rw [(stop w b h).1] at l
  have f := passes w b
  unfold crossed tickAt at g
  let u := t-pick w.length
  rw [show t=tickAt w.length u by unfold tickAt u;omega]
  exact clear _ _ _ h _ (by unfold cut;unfold tip at f;omega) (by unfold tip u;unfold tip at f;omega)

theorem decisive (h : Parity.bit w b=false) (t : Nat) :
    ¬hit (test w b (delay w b) ((clock w b).tap (Frontier.rank w.length)) t) 0 := by
  rw [tap]
  exact lost w b _ _ (passes w b).1 (passes w b).2 h _

private theorem reject {c : Clock} {t k m : Nat} {x : Row} (q : c.E+t=age k [])
    (e : Rightmost x (c.row t) (c.tap k)) (v : Word) :
    ¬parse c m x k v=true := by
  intro g
  have a := (Coupler.Rank.shared q e g (by unfold Clock.tap;omega)
    (by unfold Binary.bits;omega : k+1≤Binary.bits c m k v)).mp (by rw [Binary.digit,Binary.digit])
  have := c.decrease k
  omega

theorem displaced (h : Parity.bit w b=false) (v : Word) (m : Nat) :
    ¬parse (clock w b) m (frame (changed w b (delay w b) (Frontier.pin w b)) (finish w b-crossed w b))
        (Frontier.rank w.length) v=true := by
  have q : (clock w b).E+finish w b=age (Frontier.rank w.length) [] := by
    have z := (Frontier.Uniform.priced w b (Frontier.rank w.length) (Or.inr (by unfold Frontier.rank;omega))).2.1
    rw [show (Frontier.current w b (Frontier.rank w.length)).tape=[] from Frontier.drain w b h] at z
    exact z
  apply reject q
  rw [read,tap,single]
  have p : Rightmost (Copper.flip (frame (line w b) (crossed w b)) (Frontier.pin w b))
      (frame (line w b) (crossed w b)) (Frontier.pin w b) := by
    refine ⟨by simp [Copper.flip],?_⟩
    intro i g;rw [Copper.flip,if_neg (by omega)]
  have z := Ruler.front p (finish w b-crossed w b)
  rw [←Ruler.add (line w b),Nat.add_sub_of_le (Nat.le_of_lt (window w b h).2.1)] at z
  exact z


end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sweep
