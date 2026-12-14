import Rule30.QuickLibraryCourierLaunch

/-!
A fixed observer with no countdown. Wait for the first inequality on
two sites nine apart. One tick later read the command and the payload.
Eight more ticks later the next write is visible on another selected
site. A wrong answer does not arm the observer again.
-/
namespace Rule30.Quick.Seven.Library.Courier
open Braid Seal Packet Plan.Packed

def place (n : Nat) : Int := 86+180*↑n

def time (n : Nat) : Nat := 135+288*n

def First (x : Row) (u : Nat) : Prop :=
  (∀ s<u, run x s 0=run x s (-9)) ∧ run x u 0≠run x u (-9)

def observe (x : Row) (u : Nat) : Bool := run x (u+1) 3

def current (x : Row) (u : Nat) : Bool :=
  run x (u+1) (if observe x u then 15 else 18)

def answer (x : Row) (u : Nat) : Bool :=
  run x (u+9) (if observe x u then 13 else 10)

def Accept (x : Row) (u : Nat) : Prop := First x u ∧ answer x u=true

variable {x : Row} {i l b q : Bool} {n s t : Nat} {j : Int}

theorem place_phase (n : Nat) : Seal.phase 0 (place n)=64 := by
  unfold place Seal.phase; omega

private theorem west (h : Ready x t j q b) :
    moving x 6 (j-12)=field (t+6) (j-12) ∧
    moving x 7 (j-13)≠field (t+7) (j-13) := by
  have a : Has x (j-16) 16 0xe07 := floor h.aligned h.clear (by decide +kernel)
  have d : Has x (j-16+↑(16:Nat)) (width q) (word q b) := by
    rw [show j-16+↑(16:Nat)=j by omega]; exact h.head
  have w (q : Bool) : 16≤width q := by decide +revert
  have hw := w q
  have z (q b : Bool) :
      (Packet.evolve (join 1 16 0xe07 (word q b)) 6).testBit 4=Seal.trace 46 ∧
      (Packet.evolve (join 1 16 0xe07 (word q b)) 7).testBit 3≠Seal.trace 63 := by
    decide +revert +kernel
  have f := z q b
  rw [(a.append d).after (m:=5) 6 (by omega) 4 (by decide),
    (a.append d).after (m:=4) 7 (by omega) 3 (by decide)] at f
  have c := h.aligned
  rw [moving,moving,field,field,show Seal.phase (t+6) (j-12)=46 by unfold Seal.phase at *; omega,
    show Seal.phase (t+7) (j-13)=63 by unfold Seal.phase at *; omega,
    show j-12+↑(6:Nat)=j-16+↑(6:Nat)+↑(4:Nat) by omega,
    show j-13+↑(7:Nat)=j-16+↑(7:Nat)+↑(3:Nat) by omega]
  exact f

private theorem fixed (x : Row) (s : Nat) (v : Int) :
    run x s v=moving x s (v-↑s) := by rw [moving,Int.sub_add_cancel]

private theorem shifted (h : Ready (moving x t) t j q b) (v : Int)
    (s : Nat) (e : v+↑s<j+↑t) : run x (t+s) v=field (t+s) (v-↑(t+s:Nat)) := by
  rw [fixed,moving_add,before h.clear s _ (by omega),onward]

theorem Loaded.approach (h : Loaded x 0 (place n) i l b) (s : Nat) (hs : s≤time n) (v : Int)
    (west : v≤0) (early : s+1<time n ∨ v< -1) :
    run x s v=field s (v-↑s) := by
  by_cases e : s<40
  · rw [fixed,before h.clear s _ (by unfold place; omega),onward,Nat.zero_add]
  let k := (s-40)/8
  let u := s-40-8*k
  have a := h.start.go k
  rw [←moving_add,Nat.zero_add] at a
  have eq : s=40+8*k+u := by unfold u k; omega
  rw [eq]
  apply shifted a
  unfold time at *
  unfold edge place u k
  omega

theorem Loaded.near (h : Loaded x 0 (place n) i l b) :
    ∃ q v, Ready (moving x (time n-7)) (time n-7) (6-↑(time n-7:Nat)) q v := by
  have a := h.start.go (11+36*n)
  rw [←moving_add,Nat.zero_add,
    show 40+8*(11+36*n)=time n-7 by unfold time; omega,
    show edge (place n-65) (11+36*n)=6-↑(time n-7:Nat) by
      unfold time edge place; omega] at a
  exact ⟨_,_,a⟩

theorem Loaded.first_hit (h : Loaded x 0 (place n) i l b) : First x (time n) := by
  have gt : 7≤time n := by unfold time; omega
  have period (s : Nat) : field s (0-↑s)=field s (-9-↑s) := by
    rw [field,field,show Seal.phase s (0-↑s)=Seal.phase s (-9-↑s) by unfold Seal.phase; omega]
  obtain ⟨q,v,z⟩ := h.near
  have p := west z
  rw [←moving_add,←moving_add,
    show (6:Int)-↑(time n-7:Nat)-12=0-↑(time n-7+6:Nat) by omega,
    show (6:Int)-↑(time n-7:Nat)-13=0-↑(time n-7+7:Nat) by omega,
    Nat.sub_add_cancel gt,←fixed,←fixed] at p
  constructor
  · intro s hs
    rw [h.approach _ (by omega) (-9) (by decide) (by omega),←period]
    by_cases e : s+1<time n
    · exact h.approach _ (by omega) _ (by decide) (.inl e)
    rw [show s=time n-7+6 by omega]
    exact p.1
  rw [h.approach _ (by omega) (-9) (by decide) (by omega),←period]
  exact p.2

theorem Loaded.answers (h : Loaded x 0 (place n) i l b) :
    observe x (time n)=command i l ∧ current x (time n)=b ∧
    answer x (time n)=(b ^^ (i || l)) := by
  have c := h.start.go (4*(3+9*n))
  rw [←moving_add,Nat.zero_add,(four _ b _).1,(four _ _ _).2,
    show 40+8*(4*(3+9*n))=time n+1 by unfold time; omega,
    show edge (place n-65) (4*(3+9*n))=1-↑(time n+1:Nat) by
      unfold edge time place; omega] at c
  have e : observe x (time n)=command i l := by
    have v := c.pair.1
    rw [moving,show (1:Int)-↑(time n+1:Nat)+2+↑(time n+1:Nat)=3 by omega] at v
    exact v
  refine ⟨e,?_,?_⟩
  · have a := c.read
    rw [current,e]
    rw [moving,slot,show 1-↑(time n+1:Nat)+↑(offset (command i l))+↑(time n+1:Nat)=
      (if command i l then 15 else 18 : Int) by cases command i l <;> simp [offset] <;> omega] at a
    exact a
  have a := c.next.read
  rw [←moving_add,moving,slot,show time n+1+8=time n+9 by omega,
    show 1-↑(time n+1:Nat)-13+↑(offset (!command i l))+↑(time n+9:Nat)=
      (if command i l then 13 else 10 : Int) by cases command i l <;> simp [offset] <;> omega] at a
  rw [answer,e,a,send,command,Bool.not_not]

theorem Loaded.accept (h : Loaded x 0 (place n) i l b) (u : Nat) :
    Accept x u ↔ u=time n ∧ (b ^^ (i || l))=true := by
  have a := h.first_hit
  constructor
  · rintro ⟨f,e⟩
    have eq : u=time n := by
      by_cases k : u<time n
      · exact False.elim (f.2 (a.1 u k))
      by_cases k : time n<u
      · exact False.elim (a.2 (f.1 _ k))
      omega
    rw [eq,h.answers.2.2] at e
    exact ⟨eq,e⟩
  rintro ⟨rfl,e⟩
  exact ⟨a,h.answers.2.2.trans e⟩

end Rule30.Quick.Seven.Library.Courier
