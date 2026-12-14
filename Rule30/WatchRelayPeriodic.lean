import Rule30.WatchRelayRepeat

/-!
Uniform periodic tails for a fixed cyclic controller with arbitrary
input. A diagnostic change at a recurrent visit can alter all the
later register bits, without modifying the controller.
-/
namespace Rule30.Watched.Control.Fifteen.Relay.Cycle

open Store FeedRail

def background (ss : List Stage) (a p : Nat) (pos : 0<p) : Period :=
  ⟨List.ofFn fun i : Fin p => loop ss (a+i.val), by rw [List.length_ofFn];omega⟩

def code (ss : List Stage) (a p : Nat) (pos : 0<p) (x : Code Nat) : Encoding where
  left := background ss a p pos
  right := ⟨[false],by decide⟩
  start _ := 1-↑a
  data w := List.ofFn fun i : Fin (a+(x w <<< 1).log2+1) => source ss (x w) (1-↑a+↑i.val)

variable {ss : List Stage} {a p : Nat} {pos : 0<p}

theorem read (period : ∀ j≥a,loop ss (j+p)=loop ss j) (i : Nat) :
    (background ss a p pos).read i=loop ss (a+i) := by
  simp only [background,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<p
    · rw [Nat.mod_eq_of_lt h]
    have e : i%p=(i-p)%p := (Nat.mod_eq_sub_mod (by omega)).trans rfl
    rw [e,ih (i-p) (by omega),←period (a+(i-p)) (by omega),show a+(i-p)+p=a+i by omega]

theorem encoded (period : ∀ j≥a,loop ss (j+p)=loop ss j) (x : Code Nat) (w : List Bool) :
    (code ss a p pos x).row w=source ss (x w) := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  by_cases lt : i<1-↑a
  · rw [if_pos lt,read period,source,build,if_pos (by omega),
      show a+(1-↑a-i-1).toNat=(-i).toNat by omega]
  rw [if_neg lt]
  simp only [List.length_ofFn]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show 1-↑a+↑(i-(1-↑a)).toNat=i by omega]
  rename_i b
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [source,Control.right,short _ _ (by omega)]
  simp [Period.read]

theorem fixed (ne : ss≠[]) :
    ∃ a p : Nat, ∃ pos : 0<p, a+p≤margin ss+2^(2*cost ss) ∧
      ∀ (x : Code Nat) (w : List Bool), (code ss a p pos x).row w=source ss (x w) := by
  obtain ⟨a,p,u,l,e⟩ := tails ne
  exact ⟨a,p,u,l,encoded e⟩

variable {w : Nat} {b : Bool}

theorem alter (h : Held w true) (m : Nat) :
    let s := Flip.stage m
    let z := Watched.flip (source [s] w) 2
    Held (Flip.result m w) true ∧
    shift s.width (run z s.duration)=source [s] (Flip.result m w) := by
  let s := Flip.stage m
  have a : shift s.width (Watched.flip (source [s] w) 2)=
      Flip.modified m w (loop [s]) := by
    have e : s.rail (loop [s])=loop [s] := close [s]
    rw [Flip.modified,Flip.original,Stage.launch,e,Flip.translated]
    rfl
  dsimp only
  rw [←moved,a]
  have g := Flip.finish h m (loop [s])
  exact ⟨g.1,g.2.eq⟩

theorem opposite (m : Nat) (n : Nat) :
    value [Flip.stage m] true n=(!value [Flip.stage m] false n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [alternates,alternates,ih]

theorem two_runs (h : Held w true) (m n : Nat) :
    let s := Flip.stage m
    let z := source [s] w
    let y := Watched.flip z 2
    let t := (n+1)*s.duration
    let i : Int := 2-↑((n+1)*s.width)
    run y t i=(!run z t i) := by
  let s := Flip.stage m
  obtain ⟨u,g⟩ := alter h m
  obtain ⟨v,e⟩ := restore h [s]
  have f : Held (s.result w) false := v
  have b : shift s.width (run (source [s] w) s.duration)=source [s] (s.result w) := by
    simpa only [length,cost,Nat.add_zero,finalWord] using e
  have k := entry u [s] n
  have l := entry f [s] n
  rw [opposite,←l,←g,←b,moved,moved,shift,shift,←run_add,←run_add] at k
  simp only [tickAt,cost,gone,length,Nat.add_zero] at k
  dsimp only
  rw [Nat.succ_mul,Nat.succ_mul,Nat.add_comm,Int.natCast_add,
    show ∀ i j k : Int,i-(j+k)=i-j-k by intros;omega]
  exact k


theorem decisive (h : Held w b) (m n k : Nat)
    (live : value [Flip.stage m] b n=true) :
    let s := Flip.stage m
    let z := run (source [s] w) (n*s.duration)
    let x : Int := 2-↑(n*s.width)
    let y := Watched.flip z x
    let t := (k+1)*s.duration
    let i : Int := x-↑((k+1)*s.width)
    z x=true ∧ run y t i=(!run z t i) := by
  let s := Flip.stage m
  obtain ⟨a,g⟩ := again h [s] n
  rw [live] at a
  have p := two_runs a m k
  simp only [tickAt,gone,cost,length,Nat.add_zero] at g
  have d := Flip.translated (2-↑(n*s.width)) (n*s.width) (run (source [s] w) (n*s.duration))
  rw [show ↑(n*s.width)+(2-↑(n*s.width):Int)=2 by omega] at d
  dsimp only at p ⊢
  rw [←g,d,moved,moved,shift,shift] at p
  have r := entry h [s] n
  rw [live] at r
  simp only [tickAt,gone,cost,length,Nat.add_zero] at r
  rw [show ∀ i j k : Int,i-j-k=i-k-j by intros;omega] at p
  exact ⟨r,p⟩

end Rule30.Watched.Control.Fifteen.Relay.Cycle
