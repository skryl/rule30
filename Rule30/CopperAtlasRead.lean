import Rule30.CopperAtlasHeader

/-! Every rank in the generated bank holds its literal data simultaneously. After that bank is consumed and rewritten, the very next two ranks feed Dart. -/
namespace Rule30.Copper.Atlas
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move elapsed)
open Duo (active negative)
open Dart (Ray)
set_option maxRecDepth 4096
variable (p : Program) (w : Word)
variable (a b : Bool)

theorem rayPosition {i : Int} {j t : Nat}
    (h : Rightmost (frame (frame (seed p w a b) t) (period p w*2^j))
      (frame (seed p w a b) t) i) :
    (sender p w a b).tap j=i := by
  have f := Ruler.front ((sender p w a b).change j) t
  change Rightmost (frame (frame (seed p w a b) (period p w*101*2^j)) t) _ _ at f
  rw [←Ruler.add,Nat.add_comm,Ruler.add,Nat.mul_comm (period p w),Nat.mul_assoc] at f
  exact f.unique (Fuse.oddChange h (by decide : 101%2=1))

theorem raw (u v : Word) (d : Bool) (e : path p w=u++d::v) :
    let c := sender p w a b
    let k := index p w
    let r := c.tap (k+1+u.length)
    origin p w a b<r ∧ c.row (strobe p w a b k) r=d := by
  have h := rank (sample p w) u v d
  rw [←e] at h
  let j := index p w+1+u.length
  let r := depth (bank (sample p w) u) (d::v)
  let a₀ := origin p w a b
  have l : 0<r := h.1
  have f : Rightmost (frame (stage p w).x (period p w*2^j)) (stage p w).x ↑r := by
    rw [show period p w*2^j=(sample p w).period*2^u.length by
      unfold j;rw [Nat.pow_add,←Nat.mul_assoc];rfl]
    exact h.2.2
  have y : (sender p w a b).tap j=↑r-(-a₀) := by
    apply rayPosition p w a b (t:=book p w a b)
    apply GuardMeet.transfer (shiftFlip f (-a₀))
    intro i k
    rw [old p w a b _ (show a₀<i by omega),Copper.place,
      show -a₀+i=i-a₀ by omega]
  change a₀<(sender p w a b).tap j ∧
    frame (seed p w a b) (book p w a b) ((sender p w a b).tap j)=d
  rw [y,old p w a b _ (show a₀<↑r-(-a₀) by omega),
    show (↑r:Int)-(-a₀)-origin p w a b=↑r by change (↑r:Int)-(-a₀)-a₀=↑r;omega]
  exact ⟨by omega,h.2.1⟩

theorem firstBank :
    let c := sender p w a b
    let k := index p w
    let t := strobe p w a b k
    parse c (rawSize p w) (c.row t) k (batch p w a b)=true ∧
    ∀ u v d, path p w=u++d::v → c.row t (c.tap (k+1+u.length))=d := by
  have h := (advance p w a b (index p w)
    (fun i l => ready p w a b i (by unfold send;omega))).2.1
  rw [generated] at h
  exact ⟨h,fun u v d e => (raw p w a b u v d e).2⟩

theorem position {i : Int} {j : Nat}
    (h : Rightmost (frame ((layout p w a b).board a b) (period p w*2^j))
      ((layout p w a b).board a b) i) :
    (sender p w a b).tap j+↑(tick p w a b)=i := by
  let s := layout p w a b
  have f := ((sender p w a b).change j).after (tick p w a b)
  change Rightmost (run (frame (s.seed a b) (period p w*101*2^j)) s.time)
    (run (s.seed a b) s.time) _ at f
  rw [Fuse.shifted,s.installed,Nat.mul_comm (period p w),Nat.mul_assoc] at f
  exact f.unique (Fuse.oddChange h (by decide : 101%2=1))

theorem ranks :
    let c := sender p w a b
    let s := layout p w a b
    let t := tick p w a b
    c.tap (send p w+1)+↑t=s.upper a ∧ c.tap (send p w+2)+↑t=s.lower a := by
  let s := layout p w a b
  have h := s.both a b
  have f : s.c.period=period p w*2^(send p w+1) := speed p w
  refine ⟨position p w a b ?_,position p w a b ?_⟩
  · rw [←f];exact h.1
  rw [Nat.pow_succ 2 (send p w+1),←Nat.mul_assoc,Nat.mul_two,←f]
  exact h.2

theorem joint :
    let c := sender p w a b
    let j := send p w
    let y := c.row (strobe p w a b j)
    parse c (rawSize p w) y j (choice p w a b)=true ∧
      y (c.tap (j+1))=a ∧ y (c.tap (j+2))=(!b) := by
  have h := (advance p w a b _ (ready p w a b)).2.1
  rw [decision] at h
  refine ⟨h,?_⟩
  change run (seed p w a b) (tick p w a b)
      ((sender p w a b).tap (send p w+1)+↑(tick p w a b))=a ∧
    run (seed p w a b) (tick p w a b)
      ((sender p w a b).tap (send p w+2)+↑(tick p w a b))=(!b)
  rw [(ranks p w a b).1,(ranks p w a b).2]
  exact (layout p w a b).pins a b

end Rule30.Copper.Atlas
