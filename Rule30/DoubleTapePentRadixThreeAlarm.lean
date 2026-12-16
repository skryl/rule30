import Rule30.DoubleTapePentRadixThreeRun

/-! Periodic sequences of control blocks use one common periodic
exterior. The single sensor and the spatial alarm are exactly the
original Holly tests. These theorems apply after every accepted
rewrite at the station, including diagnostic pin interventions. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Station
open Fir (view)
open Recurrent (frame)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)
open Birch (Exterior)

def Repeats (p : Program) (n s : Nat) := 0<s ∧ ∀k,n≤k → p (k+s)=p k

variable {p : Program} {n s a d : Nat} {i : Value} {x : Row}

theorem Repeats.same (h : Repeats p n s) : deck p (n+s)=deck p n := by
  have a (m k : Nat) (l : n≤k) : build p (k+s) m=build p k m := by
    induction m generalizing k with
    | zero => rfl
    | succ m ih =>
      rw [build,build,h.2 k l,show k+s+1=k+1+s by omega,ih _ (by omega)]
  funext j
  rw [deck,deck,a _ n (by omega)]

theorem Repeats.returned (h : Repeats p n s) (g : Ready x p 0 i) (j : Int)
    (l : j≤ -1-69537*↑(n+s)) :
    right x (69537*(n+s)) j=right x (69537*n) (j+↑(69537*s:Nat)) := by
  let z := j+69537*↑(n+s)
  have u := (g.after (n+s)).base z (by unfold z;omega)
  have v := (g.after n).base z (by unfold z;omega)
  rw [Nat.zero_add,h.same] at u
  rw [Nat.zero_add] at v
  rw [right,right,show j+↑(69537*(n+s):Nat)=z by unfold z;omega,
    show j+↑(69537*s:Nat)+↑(69537*n:Nat)=z by unfold z;omega]
  exact u.trans v.symm

theorem Repeats.exterior (h : Repeats p n s) :
    ∃a d,0<d ∧ a+d≤bound (n+s) ∧ Exterior (deck p 0) a d := by
  have h0 := h.1
  have r := determines (d:=69537*s) (by omega)
    (t:=69537*(n+s)) (s:=69537*n) (by omega) (h.returned (initial p 0))
  obtain ⟨a,d,l,u,w⟩ := r.repeats
  refine ⟨69537*(n+s)+a,d,l,by unfold bound;omega,?_⟩
  intro k
  rw [show (-1:Int)-↑(69537*(n+s)+a+k+d)= -1-↑(69537*(n+s)+a+k)-↑d by omega]
  have z := w (-1-↑(69537*(n+s)+a+k)) (by omega)
  rwa [pack,pack,if_pos (by omega),if_pos (by omega)] at z

def install (p : Program) (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => deck p 0 (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun j : Fin (a+11) =>
    if j.val<a then deck p 0 (-↑a+↑j.val)
    else (data (entry (Queue.input w))).testBit (j.val-a)

theorem loaded (l : 0<d) (e : Exterior (deck p 0) a d) (w : List Bool) :
    Ready ((install p a d l).row w) p 0 (Queue.input w) := by
  constructor
  · intro j hj
    rw [Encoding.row]
    simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    split
    · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
      rw [e.read l,show (-1:Int)-↑(a+(-↑a-j-1).toNat)=j by omega]
    rw [dif_pos (by omega),if_pos (by omega),show -(↑a:Int)+↑(j- -↑a).toNat=j by omega]
  intro j hj
  have u : width (entry (Queue.input w))≤11 := (by decide : ∀i : Value,width (entry i)≤11) _
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rw [if_neg (by omega),dif_pos (by omega),if_neg (by omega),
    show (0+(↑j:Int)- -↑a).toNat-a=j by omega]

theorem periodic (h : Repeats p n s) :
    ∃e : Encoding,∀w,Ready (e.row w) p 0 (Queue.input w) := by
  obtain ⟨a,d,l,_,r⟩ := h.exterior
  exact ⟨install p a d l,loaded l r⟩


variable {y z : Row} {j : Value} {o : Control} {t k : Nat}

theorem Round.blank (g : Round x i o y) : run x 902 sensor=false := by
  have a := (Home.sent (y:=cold (arm 5752 (last o y))) g).base
  have e : run (Recurrent.frame x 25) 577 (-700)=run (fun _ => false) 577 (-700) := by
    apply light_cone
    intro j l u
    rw [a _ (by omega),cold,if_neg (by omega)]
  have b (r : Nat) (j : Int) : run (fun _ => false) r j=false := by
    induction r generalizing j with
    | zero => rfl
    | succ r ih => rw [run,step,ih,ih,ih];rfl
  rw [b] at e
  rw [show 902=13*25+577 by decide,resume]
  exact e

theorem Round.shows (g : Round x 4 o y) : detector.fires (run x 965) := by
  have q : Launched (start x) 5752 0 (last o y) := g.signal
  rw [fires]
  intro j l u
  change start x j=Home.signal j
  rw [Home.signal]
  split
  · rename_i b
    rw [q.2.1 _ b,arm,if_neg (by unfold rail;omega)]
  have a := q.2.2 j.toNat (by omega)
  rwa [show (0:Int)+↑j.toNat=j by omega] at a

theorem Ready.hears (g : Ready x p n i) (k u : Nat) (l : u≤52117) :
    run x (anchor k+u) sensor=beat (label (state (maps p) n i k)) u := by
  have a := (g.after k).round.signal.free.hears (t:=u) (by unfold rail;omega)
  rw [start,Fir.view_run,Fir.view,orbit,←run_add _ (period*k),←run_add] at a
  exact a

theorem Ready.pulse (g : Ready x p n i) (k : Nat) :
    run x (mark k) sensor=decide (state (maps p) n i k≠4) := by
  rw [show mark k=anchor k+326 by unfold anchor mark;omega,g.hears k _ (by decide)]
  exact (by decide : ∀u : Value,beat (label u) 326=decide (u≠4)) _

theorem Ready.excluded (g : Ready x p n i) (h : found x t)
    (a : t<anchor k) (l : anchor k≤t+17745) : False := by
  let v := anchor k-t
  have e : t+v=anchor k := by unfold v;omega
  apply conflict (label (state (maps p) n i k)) (d:=v) (by omega)
  · intro j
    rw [←h _ (by omega),←Nat.add_assoc,e,g.hears _ _ (by omega)]
  intro r
  rw [←h _ (by omega),show t+(v-63)=period*k+902 by unfold anchor at *;omega,run_add]
  exact (g.after k).round.blank

theorem Ready.vertical (g : Ready x p n i) (t : Nat) :
    found x t ↔ ∃k,t=anchor k ∧ state (maps p) n i k=4 := by
  constructor
  · intro h
    have l : 965≤t := by
      apply Decidable.byContradiction
      intro q
      exact g.excluded h (k:=0) (by unfold anchor;omega) (by unfold anchor;omega)
    let k := (t-965)/period
    have a : anchor k≤t ∧ t<anchor (k+1) := by unfold k anchor period;omega
    have b : t≤anchor k+51791 := by
      apply Decidable.byContradiction
      intro q
      exact g.excluded h a.2 (by unfold anchor period at *;omega)
    have w := sync (label (state (maps p) n i k)) (t-anchor k) (by
      intro j
      rw [←g.hears _ _ (by omega),←Nat.add_assoc,Nat.add_sub_of_le a.1]
      exact h _ (by omega))
    exact ⟨k,by omega,distinct _ _ w.2⟩
  rintro ⟨k,rfl,e⟩
  intro j l
  rw [g.hears _ _ (by omega),e]
  rfl

theorem Ready.spatial (g : Ready x p n i) (t : Nat) :
    detector.fires (run x t) ↔ ∃k,t=anchor k ∧ state (maps p) n i k=4 := by
  constructor
  · exact fun h => (g.vertical t).mp (confirmed h)
  rintro ⟨k,rfl,e⟩
  have h := (g.after k).round
  rw [e] at h
  rw [anchor,run_add]
  exact h.shows


private theorem move {t u : Nat} {b : Int}
    (h : run (view (run x u) b) (t-u) (-850-b)=run (view (run z u) b) (t-u) (-850-b))
    (l : u≤t) : run x t sensor=run z t sensor := by
  rw [Fir.view_run,Fir.view_run,←run_add,←run_add,Nat.add_sub_of_le l,view,view,
    show b+(-850-b)= -850 by omega] at h
  exact h

theorem Round.equal (g : Round x i o y) (h : Round z j o y)
    (l : t≤69537) (r : t≠1291) : run x t sensor=run z t sensor := by
  by_cases a : t<325
  · exact sameWest g.base h.base (by unfold sensor;omega)
  by_cases b : t<965
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 13*25≤t by omega)
    rw [resume,resume z]
    let b' := cold (arm 5752 (last o y))
    exact sameWest (Home.sent (y:=b') g).base (Home.sent (y:=b') h).base (by unfold sensor;omega)
  by_cases c : t≤59241
  · exact move (u:=965) (b:= -790)
      (g.signal.same h.signal (t:=t-965) (by omega) (by omega)) (by omega)
  apply move (u:=59241) (b:=4752) _ (by omega)
  exact o.checked.quiet (i:=i) (r:=j) (y:=y) g.arrival h.arrival (by omega) (by decide)

theorem Ready.compare (g : Ready x p n i) (h : Ready z p n j) (t : Nat) :
    run x t sensor≠run z t sensor ↔ t%period=1291 ∧
      decide (state (maps p) n i (t/period)≠4)≠decide (state (maps p) n j (t/period)≠4) := by
  have e : t=period*(t/period)+t%period := (Nat.div_add_mod _ _).symm
  by_cases q : t%period=1291
  · have b : t=mark (t/period) := by rw [q] at e;exact e
    conv => lhs;rw [b,g.pulse,h.pulse]
    rw [and_iff_right q]
  have a := (g.after (t/period)).round.equal (h.after (t/period)).round
    (t:=t%period) (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0<period))) q
  have w : run x t sensor=run z t sensor := by
    conv => lhs;rw [e,run_add]
    conv => rhs;rw [e,run_add]
    exact a
  simp [q,w]

theorem Ready.forever (g : Ready x p 0 i) (r : Repeats p 0 k)
    (h : ∀a,state (maps p) 0 i a≠4) (t : Nat) :
    run x (t+period*k) sensor=run x t sensor := by
  let a := t/period
  have e : t=period*a+t%period := (Nat.div_add_mod _ _).symm
  have s := g.after a
  have z := g.after (a+k)
  rw [Nat.zero_add] at s z
  have v : Repeats p a k := ⟨r.1,fun w _ => r.2 w (by omega)⟩
  have w : Ready (orbit x (a+k)) p a (state (maps p) 0 i (a+k)) := by
    rw [Ready,←v.same];exact z
  have l : t+period*k=period*(a+k)+t%period := by rw [Nat.mul_add];omega
  by_cases q : t%period=1291
  · have t0 : t=mark a := by rw [q] at e;exact e
    have t1 : t+period*k=mark (a+k) := by rw [q] at l;exact l
    rw [t1,t0,g.pulse,g.pulse,decide_eq_true (h _),decide_eq_true (h _)]
  conv => lhs;rw [l,run_add]
  conv => rhs;rw [e,run_add]
  exact w.round.equal s.round (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0<period))) q

end Rule30.HiddenTile.Holly.Home.Radix.Station
