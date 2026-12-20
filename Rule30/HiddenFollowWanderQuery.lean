import Rule30.HiddenFollowWanderInput
import Rule30.HiddenFollowPairAlarm

/-!
The first query picks a record. The live register traverses its
commands, and the number of low prefix states sends the selected
payload to the same fixed detector. Changing that one register
cell at the chosen row's entrance redirects every later prefix
and the table address, leaving all other cells unchanged.
-/
namespace Rule30.HiddenFollow.Phase.Wander.Count
open HiddenTile.Relay (put)
open Pair (Bits Initial)
open Tally (Placed Section)
open Grid.Revisit.PhaseCounter.Delay.Scan (Mark)
open Ruler (frame)

variable {m k n : Nat} {f g : Bits} {x : Row} {d : Bool}

theorem report (b : Rows m) (h : Initial f g k) (l : k<n) :
    Path.Report (row b n f g) (-1913) (date b k true) ((b k).payload true) := by
  obtain ⟨u,w,e,s,t,q⟩ := select (b k) true
  have p := sub b f g l
  rw [program,e,←List.append_assoc] at p
  have w1 := shorten p
  obtain ⟨a,_,c,z,_⟩ := algebra true (program b k) u
  have co := (sequence b k).2.2.1
  obtain ⟨r,i⟩ := begin b k
  obtain ⟨y,j⟩ := landing b k true
  have g := station (launch b h l) w1 (r:=date b k true) (i:=-1913) (by
    rw [show Tally.mark State.low=500 by rfl,show Tap.value State.low=true by rfl,z,co,t]
    omega) (by rw [a,s];omega) (by decide)
  rwa [show Tap.value State.low=true by rfl,c,co,q] at g

theorem current (b : Rows m) (h : Initial f g k) (l : k<n) :
    Live (run (row b n f g) (start m k)) (control m-519) true (b k).code := by
  have p := sub b f g l
  rw [program] at p
  have w := ((enter p (launch b h l)).go (u:=program b k) (v:=(b k).code))
  obtain ⟨r,i⟩ := begin b k
  rw [show Tally.mark State.low=500 by rfl,show Tap.value State.low=true by rfl,
    (sequence b k).2.2.1,←Ruler.add,r] at w
  have z := w.physical
  rwa [show (0:Int)-1194-↑(space (program b k))+↑(start m k)=control m-519 by omega] at z

theorem read (b : Record m) (h : Live x (control m-519) d b.code) :
    let t := latency m (b.index d)
    run x t (-1913)=b.payload d ∧ run x (t+3742) (-3154)=b.payload d := by
  obtain ⟨u,w,e,s,t,q⟩ := select b d
  rw [e] at h
  have z := h.go (u:=u) (v:=Cmd.op .hold::w)
  rw [s,t,q] at z
  have g := z.1.raw
  have j := z.next.1.raw
  rw [frame] at g
  rw [←Ruler.add,frame,show (Cmd.op .hold).ticks (b.payload d)=3742 by rfl,show (Cmd.op .hold).space=4983 by rfl] at j
  unfold latency control offset at g j
  rw [show 569+124100*(m:Int)-519-↑(490785*m+9966*b.index d+9966:Nat)+519+
      ↑(366685*m+9966*b.index d+7484:Nat)= -1913 by omega] at g
  rw [show 569+124100*(m:Int)-519-↑(490785*m+9966*b.index d+9966:Nat)-↑(4983:Nat)+519+
      ↑(366685*m+9966*b.index d+7484+3742:Nat)= -3154 by omega] at j
  exact ⟨g,j⟩

theorem trajectory (b : Rows m) (h : Initial f g k) (l : k<n) :
    let y := row b n f g
    let x := run y (start m k)
    let t := date b k true
    x (control m)=true ∧ Path.Report y (-1913) t ((b k).payload true) ∧
    run y (t+3742) (-3154)=(b k).payload true ∧
    ∀u,let z := put x (control m) u
       let a := latency m ((b k).index u)
       run z a (-1913)=(b k).payload u ∧ run z (a+3742) (-3154)=(b k).payload u := by
  have c := current b h l
  have e := c.1.raw
  rw [show control m-519+519=control m by omega] at e
  refine ⟨e,report b h l,?_,fun u => ?_⟩
  · have z := (read _ c).2
    rw [←run_add,←Nat.add_assoc,(landing b k true).1] at z
    exact z
  have z := c.write u
  rw [show control m-519+519=control m by omega] at z
  exact read _ z

theorem extend {j : Int} {p : Nat} {v : List Section} (a : Placed x j p v)
    (b : Tap.Supply x (j-↑(Tally.width v)) (p+Tally.shift v)) (q : Nat) :
    Placed x j p (v++List.replicate q .sample) ∧
      Tally.width (v++List.replicate q .sample)=Tally.width v+1194*q := by
  induction v generalizing j p with
  | nil =>
    simp only [List.nil_append,Tally.width,Nat.zero_add,Tally.shift,Int.natCast_zero,
      Int.sub_zero,Nat.add_zero] at b ⊢
    induction q generalizing j p with
    | zero => exact ⟨trivial,rfl⟩
    | succ q ih =>
      rw [List.replicate_succ,Placed,Tally.width]
      obtain ⟨r,g⟩ := ih trivial b.tail
      rw [g,show Section.sample.size=1194 by rfl]
      exact ⟨⟨b.head,r⟩,by omega⟩
  | cons s v ih =>
    rw [Tally.width,Tally.shift,
      show j-↑(s.size+Tally.width v)=j-↑s.size-↑(Tally.width v) by omega,←Nat.add_assoc] at b
    obtain ⟨u,z⟩ := ih a.2 b
    rw [List.cons_append,Tally.width,Tally.width,z]
    exact ⟨⟨a.1,u⟩,by omega⟩

theorem silent (b : Rows m) (h : ∀i,i<n → (f i && g i)=false) (t : Nat) (d : Bool) :
    ¬Mark (run (row b n f g) t) (-1913) d := by
  obtain ⟨u,w⟩ := extend (loaded b n f g) (tail _ _ _ _) (1913+t)
  have c := u.wait (t:=t) (q:=22+t) (fun j _ => waiting b h j) rfl
  intro r
  apply dark (i:= -1913-↑t) c (by omega) (by rw [w];omega) d
  intro i l
  rw [frame,show (-1913:Int)-↑t+↑i+↑t= -1913+↑i by omega]
  exact r i l

theorem signal (b : Rows m) (n : Nat) (f g : Bits) :
    (∃t d,Mark (run (row b n f g) t) (-1913) d) ↔ ∃i,i<n ∧ (f i && g i)=true := by
  constructor
  · rintro ⟨t,d,r⟩
    apply Classical.byContradiction
    intro h
    exact silent b (fun i l => Bool.eq_false_iff.mpr (fun e => h ⟨i,l,e⟩)) t d r
  rintro ⟨k,l,q⟩
  obtain ⟨i,a⟩ := Pair.least q
  have w : i<n := by
    by_cases z : k<i
    · have e := a.2 k z
      rw [q] at e
      contradiction
    omega
  exact ⟨date b i true,(b i).payload true,((report b a w).2.1 _).mpr rfl⟩

end Rule30.HiddenFollow.Phase.Wander.Count
