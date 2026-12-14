import Rule30.QuickArrayLive
import Rule30.Front

/-!
A stationary pair waits silently immediately to the left of the
running processor. A rightmost change from the left trips the pair
at an odd arrival tick. At phase six a longer detector reads the
sum of the actual live processor on that same row.
-/
namespace Rule30.Quick.Priority

def watch : Detector := ⟨-7,[false,true],by decide⟩

def FirstAt (d : Detector) (x : Row) (t : Nat) :=
  d.fires (run x t) ∧ ∀ u<t, ¬d.fires (run x u)

theorem watch_iff (x : Row) : watch.fires x ↔ x (-7)=false ∧ x (-6)=true := by
  constructor
  · intro p
    exact ⟨p ⟨0,by decide⟩,p ⟨1,by decide⟩⟩
  rintro ⟨a,b⟩ ⟨(_|_|i),hi⟩
  · exact a
  · exact b
  change i+2<2 at hi
  omega

private theorem align (t : Nat) (i : Int) (hi : i≤0) :
    wall (t%8) (8-i).toNat=Watched.wall (21+t) i := by
  have p : ∀ d : Fin 8, ∀ w : Fin 7,
      wall d.val (8+(7-w.val)%7)=(Watched.trace w.val).testBit ((21+d.val)%4) := by
    decide
  have a := p ⟨t%8,by omega⟩ ⟨(i%7).toNat,by omega⟩
  rw [show (21+t%8)%4=(21+t)%4 by omega] at a
  rw [Watched.wall,←a,wall,wall,show slot (8-i).toNat=slot (8+(7-(i%7).toNat)%7) by
    unfold slot;rw [if_neg (by omega),if_neg (by omega)];omega]

variable {f : Nat → Bool} {k : Nat} {x : Row}

theorem First.background (h : First f k) (t : Nat) (i : Int) (hi : i≤↑(base k)) :
    run (wire f) t i=Watched.wall t i := by
  let j : Int := i-↑(base k)
  have e (u : Nat) : Watched.wall u i=Watched.wall u j := by
    rw [Watched.wall,Watched.wall,show i%7=j%7 by unfold j base;omega]
  by_cases lo : t≤21
  · rw [e t,show i=↑(base k)+j by unfold j;omega,
      h.start t lo _ (by unfold j;omega),Watched.left _ _ (by unfold j;omega)]
  obtain ⟨d,rfl⟩ : ∃ d : Nat,t=21+d := ⟨t-21,by omega⟩
  have a : j≤0 := by unfold j;omega
  rw [e _,show i=↑(site k)+(j-8) by unfold site j;omega,
    h.left d _ (by omega),show -(j-8)=8-j by omega,align _ _ a]

theorem First.wait (h : First f k) : ¬watch.eventually (wire f) := by
  rintro ⟨t,p⟩
  rw [watch_iff,h.background t _ (by omega),h.background t _ (by omega)] at p
  have a : ∀ d : Fin 4, ¬(Watched.wall d.val (-7)=false ∧ Watched.wall d.val (-6)=true) :=
    by decide
  apply a ⟨t%4,by omega⟩
  simpa only [Watched.wall,Nat.mod_mod] using p

theorem First.trip (h : First f k) {t : Nat} (odd : t%2=1)
    (p : Rightmost x (wire f) (-7-↑t)) : FirstAt watch x t := by
  constructor
  · have a : ∀ d : Fin 4, d.val%2=1 →
        Watched.wall d.val (-7)=true ∧ Watched.wall d.val (-6)=true := by decide
    have b := a ⟨t%4,by omega⟩ (by dsimp;omega)
    simp only [Watched.wall,Nat.mod_mod] at b
    have r := p.after t
    rw [Int.sub_add_cancel] at r
    rw [watch_iff,r.2 (-6) (by omega),h.background _ _ (by omega)]
    have n := r.1
    rw [h.background _ _ (by omega)] at n
    exact ⟨Bool.eq_false_iff.mpr (fun v => n (v.trans b.1.symm)),b.2⟩
  intro u hu q
  apply h.wait
  refine ⟨u,?_⟩
  rw [watch_iff,(p.after u).2 _ (by omega),(p.after u).2 _ (by omega)] at q
  exact (watch_iff _).mpr q

def answer (b : Bool) : Detector :=
  ⟨-7,List.ofFn (fun i : Fin 17 => if i.val=0 then false else if i.val=16 then b
      else wall 6 (15-i.val)),by simp⟩

theorem answer_iff (x : Row) (b : Bool) :
    (answer b).fires x ↔ x (-7)=false ∧ (∀ i : Fin 15, x (-6+↑i.val)=wall 6 (14-i.val)) ∧
      x 9=b := by
  have a : (answer b).fires x ↔ ∀ j : Fin 17, x (-7+↑j.val)=
      if j.val=0 then false else if j.val=16 then b else wall 6 (15-j.val) := by
    constructor
    · intro p i
      have s := p ⟨i.val,by simpa only [answer,List.length_ofFn] using i.isLt⟩
      simpa only [answer,List.get_eq_getElem,List.getElem_ofFn] using s
    intro p i
    have s := p ⟨i.val,by simpa only [answer,List.length_ofFn] using i.isLt⟩
    simpa only [answer,List.get_eq_getElem,List.getElem_ofFn] using s
  rw [a]
  constructor
  · intro p
    refine ⟨p ⟨0,by decide⟩,?_,p ⟨16,by decide⟩⟩
    intro i
    have r := p ⟨i.val+1,by omega⟩
    simp only [show i.val+1≠0 by omega,show i.val+1≠16 by omega,if_false,
      show (-7:Int)+↑(i.val+1:Nat)= -6+↑i.val by omega,show 15-(i.val+1)=14-i.val by omega] at r
    exact r
  rintro ⟨p,q,r⟩ j
  split
  · rename_i h
    rw [h]
    exact p
  split
  · rename_i h
    rw [h]
    exact r
  have y := q ⟨j.val-1,by omega⟩
  rw [show (-6:Int)+↑(j.val-1:Nat)= -7+↑j.val by omega,show 14-(j.val-1)=15-j.val by omega] at y
  exact y

theorem detected {b : Bool} (a : (answer b).fires x) : watch.fires x := by
  obtain ⟨p,q,_⟩ := (answer_iff x b).mp a
  have z := q ⟨0,by decide⟩
  have a : wall 6 14=true := by decide
  exact (watch_iff x).mpr ⟨p,by simpa using z.trans a⟩

def date (n : Nat) := 27+8*n
def request (n : Nat) : Int := -7-↑(date n)

theorem First.reply (h : First f 0) {n : Nat} (p : Rightmost x (wire f) (request n)) :
    FirstAt watch x (date n) ∧
      (∀ b : Bool, (answer b).fires (run x (date n)) ↔ run (wire f) (date n) 9=b) ∧
      (∀ i : Int, -7<i → run x (date n) i=run (wire f) (date n) i) := by
  have w := h.trip (show date n%2=1 by unfold date;omega) p
  have e := (p.after (date n)).2
  rw [request,Int.sub_add_cancel] at e
  refine ⟨w,?_,e⟩
  intro b
  rw [answer_iff,e 9 (by omega)]
  refine ⟨fun u => u.2.2,fun u => ⟨((watch_iff _).mp w.1).1,?_,u⟩⟩
  intro i
  rw [e _ (by omega),show date n=21+(8*n+6) by unfold date;omega,
    show (-6:Int)+↑i.val=↑(site 0)+(↑i.val-14) by change _=(8:Int)+_;omega,
    h.left _ _ (by omega),show (8*n+6)%8=6 by omega,show (-(↑i.val-14):Int).toNat=14-i.val by omega]

theorem First.sampled (h : First f 0) {n : Nat} (p : Rightmost x (wire f) (request n)) :
    FirstAt (answer true) x (date n) ↔ (lamp 0).fires (run (wire f) (date n)) := by
  obtain ⟨w,a,_⟩ := h.reply p
  have b := h.late (8*n+6)
  rw [show 21+(8*n+6)=date n by unfold date;omega,show (8*n+6)%8=6 by omega] at b
  rw [b,FirstAt,a true]
  exact ⟨fun u => ⟨rfl,u.1⟩,fun u => ⟨u.2,fun t ht s => w.2 t ht (detected s)⟩⟩

end Rule30.Quick.Priority
