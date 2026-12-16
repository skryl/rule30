import Rule30.WatchHeadCanalRetimeSend

/-! All gates use the same fixed clock, including inversion.
The gate schedule never needs the packet's actual arrival time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime

def station (d : Int) (k : Nat) := d-41*↑k

def bits (G : Nat → Gate) (a : Bool) : Nat → Bool
  | 0 => a
  | n+1 => out (G n) (bits G a n)

def flight (x : Row) (d : Int) (G : Nat → Gate) : Nat → Row
  | 0 => x
  | t+1 => step (low (flight x d G t) (station d (t/129)-41) (port (G (t/129)) (t%129)))

def chunk (x : Row) (d : Int) (G : Nat → Gate) (n t : Nat) :=
  flight x d G (129*n+t)

def whenSent (G : Nat → Gate) (a : Bool) (n : Nat) :=
  129*n+due (bits G a (n+1))

variable {x : Row} {d : Int} {a : Bool}

theorem nextStation (d : Int) (n : Nat) :
    station d (n+1)=station d n-41 := by unfold station;omega

theorem unedited (x : Row) (d : Int) :
    flight x d (fun _ => .wire)=run x := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [flight,ih,show port .wire (t%129)=0 by simp [port],plain];rfl

theorem unchanged (a : Bool) (n : Nat) : bits (fun _ => .wire) a n=a := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem rule (x : Row) (d : Int) (G : Nat → Gate) (n : Nat) :
    follows (chunk x d G n) (station d n-41) (G n) := by
  intro i l
  rw [chunk,←Nat.add_assoc,flight,show (129*n+i)/129=n by omega,
    show (129*n+i)%129=i by omega]
  rfl

theorem Ready.chain (h : Ready x d a) (G : Nat → Gate) (n : Nat) :
    Ready (chunk x d G n 0) (station d n) (bits G a n) := by
  induction n with
  | zero => simpa [chunk,station,bits,flight] using h
  | succ n ih =>
    obtain ⟨_,_,q,_⟩ := ih.send (rule x d G n)
    rw [nextStation,bits,chunk,show 129*(n+1)+0=129*n+129 by omega]
    exact q

theorem Ready.stage (h : Ready x d a) (G : Nat → Gate) (n : Nat) :
    Sends (chunk x d G n) (station d (n+1)) (G n) (bits G a n) := by
  rw [nextStation]
  exact (h.chain G n).send (rule x d G n)

theorem Ready.arrives (h : Ready x d a) (G : Nat → Gate) (n : Nat) :
    let y := flight x d G
    let b := station d (n+1)
    let t := whenSent G a n
    Pulse (y t) b ∧ ∀i<t,¬hit (y i) b := by
  dsimp only
  refine ⟨(h.stage G n).2.1,?_⟩
  intro i l
  by_cases u : 129*n≤i
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le u
    unfold whenSent at l
    exact ((h.stage G n).1 k (by rw [bits] at l;omega)).1
  let j := i/129
  have e : j<n := by unfold j;omega
  have r := (h.stage G j).2.2.2 (n-j-1) (i%129) (by omega)
  rw [chunk,show 129*j+i%129=i by unfold j;omega,
    show station d (j+1)-41*↑(n-j-1+1:Nat)=station d (n+1) by unfold station;omega] at r
  exact r

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime
