import Rule30.HiddenTilePineReplay

/-! Vary the first tape between 00 and 01 on one literal input
tap. Its generated output now controls the whole infinite stream.
The finite patch and periodic tails are uniform in the input. -/
namespace Rule30.HiddenTile.Pine.Stream
open Fir (view view_run Output)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)
open Birch (Exterior)
open Reed (history)

def mouth (f : Feed) := view (supply f 0) (-1)
def Launch (x : Row) (f : Feed) (s b : Bool) := Ready x s b (mouth f)

variable {x : Row} {f : Feed} {s b : Bool} {n p a d : Nat}

theorem delivered (q : Output x b (mouth f)) : Aligned (view x 1) f 0 b := by
  refine ⟨by simpa [view] using q.1,?_⟩
  intro i hi
  rw [view,q.2 _ (by omega),mouth,view,show -1+(1+i)=i by omega]

theorem Launch.active (g : Launch x f s b) :
    Aligned (view (run x 4323) 1) f 0 (s && b) := delivered (Ready.output g)

theorem Launch.writer (g : Launch x f s true) :
    Aligned (view (history x 6 72 4323) 1) f 0 false := delivered (Ready.writer g)

theorem Launch.child (g : Launch x f s true) :
    Aligned (view (history x 790 849 4323) 1) f 0 false := delivered (Ready.child g)

theorem Launch.resumes (g : Launch x f s b) (k : Nat) (i : Int) (l : i<0) :
    run x (4323+elapsed k) (1+(-7156*↑k+i))=supply f k i := by
  have z := g.active.returned k i l
  rwa [view_run,←run_add,view,Nat.zero_add] at z

theorem Launch.skew (r : Repeats f n p) (g : Launch x f s b) (i : Int)
    (l : i≤ -4323-16971*↑(n+p)) :
    right x (4323+elapsed (n+p)) i=right x (4323+elapsed n) (i+↑(16971*p:Nat)) := by
  let j := i+4322+16971*↑(n+p)
  have u := g.resumes (n+p) j (by unfold j;omega)
  have w := g.resumes n j (by unfold j;omega)
  rw [r.same] at u
  rw [right,right,show i+↑(4323+elapsed (n+p))=1+(-7156*↑(n+p)+j) by unfold j elapsed;omega,
    show i+↑(16971*p:Nat)+↑(4323+elapsed n)=1+(-7156*↑n+j) by unfold j elapsed;omega,u,w]

def range (k : Nat) := 4323+16971*k+2^(2*(4323+elapsed k))
def fixed (f : Feed) := source false false (mouth f)

theorem fixedWest (r : Repeats f n p) :
    ∃a d,0<d ∧ 4321≤a ∧ a+d≤range (n+p) ∧ Exterior (fixed f) a d := by
  have g : Launch (fixed f) f false false := fun _ _ => rfl
  have q := r.1
  have e := determines (d:=16971*p) (by omega)
    (t:=4323+elapsed (n+p)) (s:=4323+elapsed n) (by unfold elapsed;omega) (g.skew r)
  obtain ⟨a,d,l,u,w⟩ := e.repeats
  refine ⟨4323+16971*(n+p)+a,d,l,by omega,by unfold range;omega,?_⟩
  intro k
  rw [show (-1:Int)-↑(4323+16971*(n+p)+a+k+d)= -1-↑(4323+16971*(n+p)+a+k)-↑d by omega]
  exact w _ (by omega)

def encode (f : Feed) (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => fixed f (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun i : Fin (4340+a) =>
    source (w.head?.getD false) (w[1]?.getD false) (mouth f) (-↑a+↑i.val)

theorem placement (l : 0<d) (h : 4321≤a) (e : Exterior (fixed f) a d) (s b : Bool) :
    Launch ((encode f a d l).row [s,b]) f s b := by
  intro i hi
  rw [Encoding.row]
  simp only [encode,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rename_i z
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [e.read l,show (-1:Int)-↑(a+(-↑a-i-1).toNat)=i by omega,fixed,
      source,source,if_pos (by omega),if_pos (by omega)]
  rw [dif_pos (by omega),show -(↑a:Int)+↑(i- -↑a).toNat=i by omega]
  rfl

theorem seeded (r : Repeats f n p) :
    ∃a d,∃l : 0<d,a+d≤range (n+p) ∧
      ∀s b,Launch ((encode f a d l).row [s,b]) f s b := by
  obtain ⟨a,d,l,h,u,e⟩ := fixedWest r
  exact ⟨a,d,l,u,placement l h e⟩

end Rule30.HiddenTile.Pine.Stream
