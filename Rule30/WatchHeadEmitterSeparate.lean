import Rule30.WatchHeadEmitterMachine

/-!
Opposite active settings differ on the lower half-line at
all ages. This remains true for arbitrarily shifted clocks.
A separate argument uses the archive and the upper seam to
distinguish all inputs, even under spatial translations.
-/
namespace Rule30.HeadEmitter
open Ruler (frame add)
open HeadRom (Deck)
open Rotor.Front.Pair.Compass.Pulse (Word)

theorem distinct {c b : Bool} {d e : Deck} {s t : Nat} (a : c≠b) (u : 0<s) (v : 0<t) :
    ∃ j,j≤1-2*(↑(max s t):Int) ∧ frame (seed c d) s j≠frame (seed b e) t j := by
  have f := edgeAt c d s
  have g := edgeAt b e t
  by_cases lt : s<t
  · refine ⟨edge t,by unfold edge;omega,?_⟩
    rw [f.2 _ (by unfold edge;omega),g.1];decide
  by_cases gt : t<s
  · refine ⟨edge s,by unfold edge;omega,?_⟩
    rw [g.2 _ (by unfold edge;omega),f.1];decide
  obtain rfl : s=t := by omega
  obtain ⟨n,rfl⟩ : ∃ n,s=n+1 := ⟨s-1,by omega⟩
  refine ⟨edge (n+1)+3,by unfold edge;omega,?_⟩
  change lip c d (n+1) 3≠lip b e (n+1) 3
  rw [echo,echo,conductor,conductor]
  cases decide ((n+1)%2=1) <;> simp [a]

theorem branches (p : Book) (u v : Word) (s t : Nat) :
    ∃ j,j≤ -1-2*(↑(max s t):Int) ∧
      frame ((encoding p frontBit).row (false::u)) s j≠
        frame ((encoding p frontBit).row (true::v)) t j := by
  rw [input,input,state,state,row,row,live,live,←add,←add]
  obtain ⟨j,h,a⟩ := distinct (c:=false) (b:=true)
    (d:=deck (catalog p (false::u))) (e:=deck (catalog p (true::v)))
    (s:=32*HeadRom.launch 0 (false::u)+1+s) (t:=32*HeadRom.launch 0 (true::v)+1+t)
    (by decide) (by omega) (by omega)
  exact ⟨j,by omega,a⟩

theorem seam (c : Bool) (d : Deck) (s : Nat) :
    Rightmost (frame (frame (seed c d) s) 15) (frame (seed c d) s) 17 := by
  have h := HeadRom.fixed d s
  rw [←add] at h ⊢
  constructor
  · rw [upper _ _ _ _ (by decide),upper _ _ _ _ (by decide)]
    exact h.1
  intro j a
  rw [upper _ _ _ _ (by omega),upper _ _ _ _ (by omega)]
  exact h.2 j a

theorem position {c b : Bool} {d e : Deck} {s t : Nat} {k : Int}
    (h : ∀ i,frame (seed c d) s i=frame (seed b e) t (i+k)) : k=0 := by
  have x := seam c d s
  have y := seam b e t
  by_cases p : 0<k
  · have z := x.1
    rw [HeadRom.shifted h,h] at z
    exact False.elim (z (y.2 _ (by omega)))
  by_cases n : k<0
  · have z := x.2 (17-k) (by omega)
    rw [HeadRom.shifted h,h,show (17:Int)-k+k=17 by omega] at z
    exact False.elim (y.1 z)
  omega

theorem age {c b : Bool} {d e : Deck} {s t : Nat}
    (h : frame (seed c d) s=frame (seed b e) t) : s=t := by
  have a := edgeAt c d s
  have z := edgeAt b e t
  rw [h] at a
  by_cases p : s<t
  · have w := a.2 (edge t) (by unfold edge;omega)
    rw [z.1] at w;contradiction
  by_cases r : t<s
  · have w := z.2 (edge s) (by unfold edge;omega)
    rw [a.1] at w;contradiction
  omega

theorem resetBank {c b : Bool} {d e : Deck} {s : Nat}
    (h : frame (seed c d) s=frame (seed b e) s) (i : Int) (a : 0≤i) :
    HeadRom.seed d i=HeadRom.seed e i := by
  have g := congrArg (fun x => frame x (30-s%30) i) h
  dsimp only at g
  rw [←add,←add,upper _ _ _ i a,upper _ _ _ i a,
    HeadRom.reduce (by decide) (HeadRom.reset d) _ _ a,
    HeadRom.reduce (by decide) (HeadRom.reset e) _ _ a,
    show (s+(30-s%30))%30=0 by omega,Ruler.origin,Ruler.origin] at g
  exact g

def archive (p : Catalog) (i : Nat) :=
  HeadRom.lane (place false (HeadRom.boundary (source p false)+i))+150

theorem stored (p : Catalog) (i : Nat) (a : i≤p.input.length) :
    HeadRom.pair (HeadRom.seed (deck p)) (archive p i)=HeadRom.tag p.input[i]? := by
  let r := source p false
  have h : HeadRom.boundary r+i<(record p false).length :=
    HeadRom.archiveSize r p.marker i a
  have e := HeadRom.card _ _ (within p false _ h)
  let j := HeadRom.lane (place false (HeadRom.boundary r+i))
  change (HeadRom.seed _ (j+150),HeadRom.seed _ (j+150+1))=_
  rw [show j+150+1=j+↑(151:Nat) by omega,show j+150=j+↑(150:Nat) by omega,
    ←e 150 (by decide),←e 151 (by decide),HeadRom.tile,entry,record,HeadRom.archiveIndex]
  change (_,_) = HeadRom.tag p.input[i]?
  unfold source
  dsimp only
  cases p.input[i]? with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

theorem recover (p : Book) {u v : Word}
    (h : ∀ j≥0,HeadRom.seed (deck (catalog p u)) j=HeadRom.seed (deck (catalog p v)) j) :
    u=v := by
  have both (i : Nat) (a : i≤u.length) (b : i≤v.length) : u[i]?=v[i]? := by
    apply HeadRom.tagUnique
    have x := stored (catalog p u) i a
    have y := stored (catalog p v) i b
    have z : archive (catalog p u) i=archive (catalog p v) i := rfl
    rw [HeadRom.pair,z,h _ (by unfold archive HeadRom.lane;omega),
      h _ (by unfold archive HeadRom.lane;omega)] at x
    exact x.symm.trans y
  apply List.ext_getElem?
  intro i
  by_cases a : i≤u.length ∧ i≤v.length
  · exact both i a.1 a.2
  by_cases b : u.length<v.length
  · have e := both u.length (Nat.le_refl _) (by omega)
    rw [List.getElem?_eq_none (by omega),List.getElem?_eq_getElem b] at e
    contradiction
  by_cases b : v.length<u.length
  · have e := both v.length (by omega) (Nat.le_refl _)
    rw [List.getElem?_eq_getElem b,List.getElem?_eq_none (by omega)] at e
    contradiction
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

theorem disjoint (p : Book) (f : Word → Bool) {u v : Word} {s t : Nat} {k : Int}
    (h : ∀ i,run ((encoding p f).row u) s i=run ((encoding p f).row v) t (i+k)) :
    u=v ∧ s=t ∧ k=0 := by
  have g (i : Int) :
      frame (seed (f u) (deck (catalog p u))) (32*HeadRom.launch 0 u+1+s) i=
      frame (seed (f v) (deck (catalog p v))) (32*HeadRom.launch 0 v+1+t) (i+(↑s+k-↑t)) := by
    have z := h (i+↑s)
    rw [input,input,state,state,row,row,live,live] at z
    rw [add _ _ s,add _ _ t]
    unfold Ruler.frame at z ⊢
    rw [show i+((s:Int)+k-↑t)+↑t=i+↑s+k by omega]
    exact z
  have a := position g
  simp only [a,Int.add_zero] at g
  have b := age (funext g)
  rw [b] at g
  have d := recover p (resetBank (funext g))
  subst v
  exact ⟨rfl,by omega,by omega⟩

end Rule30.HeadEmitter
