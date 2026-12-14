import Rule30.Crossing.Connect

/-!
A finite chain of physical selectors. The same two input cells
determine the first encounter and every subsequent encounter.
-/
namespace Rule30.PhaseReader.Memory.Route.Connect
open MovingCounter Packet Plan.Packed Routing Strip

def program : Nat → Row
  | 0 => fun _ => false
  | n+1 => scan.fill (link.fill (program n) (118*n)) (40+118*n)

def Ready (x : Row) (n : Nat) (s : Bool) :=
  Op.Pins x (118*n) (program n) ∧ Header x s

/-- The argument n counts the links. There are n+1 encounters. -/
def initial (n : Nat) (u v : Bool) : Row := fun i =>
  if i < -118*(↑n+1) then false
  else if i < -78 then loader.fill (fun j => program (n+1) (j-78)) (40+118*n) (i-17)
  else Branch.raw u v i

theorem direct (n : Nat) (u v : Bool) :
    initial n u v 17 = u ∧ initial n u v 18 = v ∧
    ∀ i : Int, i ≠ 17 → i ≠ 18 → initial n u v i = initial n false false i := by
  refine ⟨?_,?_,?_⟩
  · rw [initial,if_neg (by omega),if_neg (by decide)]
    exact (Branch.inputs u v).1
  · rw [initial,if_neg (by omega),if_neg (by decide)]
    exact (Branch.inputs u v).2
  · intro i h₁ h₂
    rw [initial,initial,Branch.direct u v i h₁ h₂]

theorem blank (n : Nat) (u v : Bool) (i : Int)
    (outside : i < -118*(↑n+1) ∨ 37 < i) : initial n u v i = false := by
  unfold initial
  split
  · rfl
  rw [if_neg (by omega)]
  exact Branch.exterior u v i (by omega)

private theorem raw_eq (n : Nat) (u v : Bool) (i : Int) (h : -78 ≤ i) :
    initial n u v i = Branch.raw u v i := by
  rw [initial,if_neg (by omega),if_neg (by omega)]

private theorem first (n : Nat) (u v : Bool) :
    let x := front (initial n u v) 11
    scan.Present x ∧ Header x (Branch.selector u v) := by
  intro x
  let s := Branch.selector u v
  have cert : ∀ a b : Bool,
      agree (78+size (Branch.selector a b)) (evolve (Branch.word a b) 11)
        (join 1 78 scan.bits (word (Branch.selector a b) false)) = true := by decide +kernel
  have a : Has (initial n u v) (-78) (78+size s+22) (Branch.word u v) := by
    intro i _
    rw [raw_eq _ _ _ _ (by omega),Branch.raw,if_neg (by omega),
      show (-(78:Int)+i+78).toNat=i by omega]
  have launch : Has x (-78) (78+size s) (join 1 78 scan.bits (word s false)) := by
    have e := (a.after (m:=78+size s) 11 (by omega)).replace (Nat.le_refl _) (cert u v)
    intro i hi
    rw [e i hi]
    unfold x front
    congr 1
    omega
  have p := launch.split
  rw [show -(78:Int)+↑(78:Nat) = 0 by decide] at p
  exact p

private theorem preload (n : Nat) (u v : Bool) :
    let target : Row := fun j => program (n+1) (j-78)
    Op.Pins (atSite (initial n u v) 17) (loader.width+(40+118*n))
      (loader.fill target (40+118*n)) := by
  intro target i lo hi
  change -(↑(95+(40+118*n):Nat):Int) ≤ i at lo
  rw [atSite]
  by_cases early : i < -95
  · rw [initial,if_neg (by omega),if_pos (by omega),show 17+i-17=i by omega]
  have pos := (loader.fills target (40+118*n)).1
  have e : loader.bits.testBit (i+95).toNat =
      loader.fill target (40+118*n) i := by
    have z := pos (i+95).toNat (by change (i+95).toNat < 95; omega)
    rwa [show -(loader.width:Int)+↑(i+95).toNat=i by change -(95:Int)+_ = i; omega] at z
  have tab : ∀ a b : Bool, ∀ j : Fin 95,
      (Branch.word a b).testBit j.val = loader.bits.testBit j.val := by decide +kernel
  rw [← e,raw_eq _ _ _ _ (by omega),Branch.raw,if_neg (by omega),
    show 17+i+78=i+95 by omega]
  exact tab u v ⟨(i+95).toNat,by omega⟩

theorem loaded (n : Nat) (u v : Bool) :
    Ready (front (initial n u v) 11) (n+1) (Branch.selector u v) := by
  obtain ⟨cmd,h⟩ := first n u v
  refine ⟨?_,h⟩
  have spare := (advance safeLoader (preload n u v)).2
  have head := (scan.fills (link.fill (program n) (118*n)) (40+118*n)).1
  intro i lo hi
  by_cases near : -78 ≤ i
  · have e := cmd (i+78).toNat (by change (i+78).toNat<78;omega)
    have g := head (i+78).toNat (by change (i+78).toNat<78;omega)
    rw [show -(scan.width:Int)+↑(i+78).toNat=i by change -(78:Int)+_ = i;omega] at e g
    exact e.symm.trans g
  have t := spare (i+78) (by omega) (by omega)
  rw [turn_eq,local_eq,atSite,atSite,
      show 17+(-(loader.width:Int)+(i+78))=i by change 17+(-(95:Int)+_)=i;omega] at t
  dsimp only at t
  rw [show i+78-78=i by omega] at t
  exact t

variable {x : Row} {n : Nat} {s : Bool}

theorem Ready.head (h : Ready x (n+1) s) :
    scan.Present x ∧ link.Present (scan.turn x) ∧ Op.Pins (finish x) (118*n) (program n) := by
  have pin := h.1
  rw [program,show 118*(n+1)=scan.width+(40+118*n) by change _=78+_;omega] at pin
  obtain ⟨p,q⟩ := advance safeScan pin
  exact ⟨p,advance safeLink q⟩

theorem Ready.next (h : Ready x (n+1) s) : Ready (finish x) n s := by
  obtain ⟨p,q,r⟩ := h.head
  exact ⟨r,(renewed p h.2 q).1⟩

theorem Ready.output (h : Ready x (n+1) s) : chosen x s 0 = s :=
  value h.head.1 h.2 h.head.2.1

theorem Ready.disabled (h : Ready x (n+2) s) : chosen (changed x s) s 0 = !s := by
  obtain ⟨p,q,_⟩ := h.head
  have alt : scan.Present (changed x s) := by
    intro i hi
    exact (h.next.head.1 i hi).trans
      (intact q s _ (by change -(78:Int)+↑i < 0; change i<78 at hi;omega))
  exact inactive alt (renewed p h.2 q).2

def view (x : Row) (k : Nat) := atSite (front x (11+78*k)) (-118*k)

theorem view_next (x : Row) (k : Nat) : view x (k+1) = finish (view x k) := by
  simp only [view,finish,turn_eq,local_eq,← combine]
  funext i
  simp only [atSite]
  rw [show 11+78*(k+1) = 11+78*k+(scan.ticks+link.ticks) by
    change _ = 11+78*k+(52+26);omega]
  congr 1
  change _ = -118*↑k+(-(78:Int)+(-(40:Int)+i))
  omega

theorem sequence (n : Nat) (u v : Bool) (k : Nat) (hk : k ≤ n) :
    Ready (view (initial n u v) k) (n-k+1) (Branch.selector u v) := by
  induction k with
  | zero =>
    have eq (x : Row) : view x 0 = front x 11 := by funext i; simp [view,atSite]
    rw [eq,Nat.sub_zero]
    exact loaded n u v
  | succ k ih =>
    have p := ih (by omega)
    rw [show n-k+1=n-(k+1)+2 by omega] at p
    rw [view_next]
    exact p.next

def tick (k : Nat) (s : Bool) := 63+78*k+delay s
def site (k : Nat) (s : Bool) : Int := -78-118*k+tick k s

theorem selected_site (x : Row) (k : Nat) (s : Bool) :
    chosen (view x k) s = atSite (run x (tick k s)) (site k s) := by
  rw [chosen_eq,view,local_eq,← combine,show 11+78*k+(52+delay s)=tick k s by
    unfold tick;omega]
  funext i
  rw [atSite,atSite,front,atSite,site]
  congr 1
  omega

/-- Every selected answer, on one orbit from two direct input bits. -/
theorem result (n : Nat) (u v : Bool) (k : Nat) (hk : k ≤ n) :
    let s := Branch.selector u v
    run (initial n u v) (tick k s) (site k s) = s := by
  intro s
  have p := (sequence n u v k hk).output
  rwa [selected_site,atSite,Int.add_zero] at p

/-- Flipping just one selected answer changes the next one. -/
theorem Ready.flipped {k : Nat} (h : Ready (view x k) (n+2) s) :
    let t := tick k s
    let j := site k s
    let flipped := edit (run x t) j (!s)
    run flipped 78 (j-40) = !s := by
  intro t j flipped
  have e := h.disabled
  rw [chosen_eq,changed,local_eq,← combine,
    show 26-delay s+(52+delay s)=78 by
      cases s <;> decide,
    selected_site] at e
  have turn : edit (atSite (run x t) j) 0 (!s) = atSite flipped j := by
    funext i
    unfold flipped
    simp [edit,atSite,show (j+i=j)=(i=0) by apply propext; omega]
  rw [turn,atSite,atSite,front,shift,
    show j+(-40+(-78+0)+↑(78:Nat))=j-40 by omega] at e
  exact e

theorem response (n : Nat) (u v : Bool) (k : Nat) (hk : k < n) :
    let s := Branch.selector u v
    let t := tick k s
    let j := site k s
    let flipped := edit (run (initial n u v) t) j (!s)
    run flipped 78 (j-40) = !s := by
  have p := sequence n u v k (by omega)
  rw [show n-k+1=(n-k-1)+2 by omega] at p
  exact p.flipped

end Rule30.PhaseReader.Memory.Route.Connect
