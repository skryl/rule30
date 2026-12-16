import Rule30.TrackLyricTrail

/-! A path which crosses every sufficiently far western ray reads
an injective history on any family sharing a long enough eastern
tail. Two genuine looping CM2 inputs give different such histories.
Consequently no single raw bit value is a sound positive alarm on
this class of paths, even after an arbitrary fixed startup cutoff. -/
namespace Rule30.TrackLyric.Rays
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin
open Track.Latch.Fixed (program)
open scoped List
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 1200

def crosses (site : Nat → Int) :=
  ∀cut : Nat,∃k : Int,∀j : Int,j≤k → ∃t : Nat,cut≤t ∧ site t=j+t

def read (site : Nat → Int) (x : Row) (t : Nat) := run x t (site t)

theorem recovers {site : Nat → Int} {x y : Row} {cut : Nat} {k : Int}
    (h : ∀j : Int,j≤k → ∃t : Nat,cut≤t ∧ site t=j+t)
    (e : ∀j,k<j → x j=y j)
    (same : ∀t,cut≤t → read site x t=read site y t) : x=y := by
  have prev (n : Nat) : ∀j : Int,k-n<j → x j=y j := by
    induction n with
    | zero => intro j l; exact e _ (by omega)
    | succ n ih =>
      intro j l
      by_cases a : k-n<j
      · exact ih _ a
      obtain ⟨t,u,r⟩ := h j (by omega)
      apply Classical.byContradiction
      intro b
      have z := Ruler.front (x:=x) (y:=y) (j:=j) ⟨b,fun i g => ih i (by omega)⟩ t
      have f := same t u
      rw [read,read,r] at f
      exact z.1 f
  funext j
  exact prev ((k-j).toNat+1) j (by omega)

def tape (n : Nat) := Sender.input Two.CM.example3 ⟨0,0,n⟩
def board (n : Nat) := Epoch.cm Two.CM.example3 ⟨0,0,n⟩

theorem edge (p : CTS.Program) (u : List Bool) :
    (Queue.code p).row u (Queue.start p u)=true := by
  rw [Queue.encoded,Queue.prepared,Ruler.frame,Queue.start]
  have a := ((Queue.panel p).e.start.after (Queue.stamp p u)).1
  change run _ _ (0-↑(Queue.stamp p u))=true at a
  rwa [show -2*↑(Queue.stamp p u:Nat)+↑(Queue.stamp p u:Nat)=0-↑(Queue.stamp p u:Nat)
    by omega]

theorem separate (k : Int) :
    ∃m n : Nat,board m≠board n ∧ ∀j,k<j → board m j=board n j := by
  let m := (Queue.stop program-k).toNat+1
  let n := m+Queue.stamp program (tape m)+1
  have c : n≤(tape n).length := Nat.le_trans (Epoch.stemBound n) (Half.loop n).length_le
  have b := Nat.le_trans c (Epoch.ageBound program _)
  have a : Queue.start program (tape n)<Queue.start program (tape m) := by
    unfold Queue.start
    unfold n at b ⊢
    omega
  have l : 1≤(Weave.input (Half.stem (2^m))).length := Nat.le_trans (by unfold m;omega)
    (Epoch.stemBound m)
  have z := Half.large Two.CM.example3 0 n
  have e : m≤n := by unfold n;omega
  have y := Epoch.initial program (g:=fun _ => -k) 0 l (Half.loop m)
    (Half.larger Two.CM.example3 0 n (n:=m) (by omega)) 0
    (by dsimp only
        have s := Epoch.stemBound m
        have r : Queue.stop program-k<↑m := by unfold m;omega
        omega)
  refine ⟨m,n,?_,?_⟩
  · intro eq
    have d := congrFun eq (Queue.start program (tape n))
    change (Queue.code program).row (tape m) _=(Queue.code program).row (tape n) _ at d
    rw [Queue.encoded,Queue.outside _ _ _ (.inl a),edge] at d
    exact Bool.false_ne_true d
  intro j l
  have d := congrFun (congrFun y 0) (j-k).toNat
  simp only [Epoch.scene,Epoch.path,Nat.zero_add,run] at d
  rw [show (↑(0:Nat):Int)- -k-↑(0:Nat)+↑(0:Nat)+↑(j-k).toNat=j by omega] at d
  exact d

theorem alarm {site : Nat → Int} (h : crosses site) (cut : Nat) (value : Bool) :
    ∃n t : Nat,cut≤t ∧ read site (board n) t=value := by
  obtain ⟨k,a⟩ := h cut
  obtain ⟨m,n,b,c⟩ := separate k
  apply Classical.byContradiction
  intro none
  apply b
  apply recovers a c
  intro t l
  have f : read site (board m) t≠value := fun z => none ⟨m,t,l,z⟩
  have g : read site (board n) t≠value := fun z => none ⟨n,t,l,z⟩
  cases value <;> simp_all

theorem unsound {site : Nat → Int} (h : crosses site) (cut : Nat) (value : Bool) :
    ¬∀p s,(∃t,cut≤t ∧ read site (Epoch.cm p s) t=value) → Two.CM.Terminates p s := by
  intro r
  obtain ⟨n,t,l,e⟩ := alarm h cut value
  exact Nat.lt_irrefl 0 ((Two.CM.example3_result 0 n).mp
    (r Two.CM.example3 ⟨0,0,n⟩ ⟨t,l,e⟩))

end Rule30.TrackLyric.Rays
