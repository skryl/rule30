import Rule30.DoubleLiveTransferRead

/-!
Reusable transfer layouts. Only the left half and the position of
the last one are prescribed. Arbitrary data between them are allowed
at entry to either loop. Every completed pair of instructions returns
the full layout for the new pair of registers.
-/
namespace Rule30.Two.Transfer
open Double.Live
open Double (Edge)

/-- The X to Y loop. One unit changes 1+64*(X+2Y) by 64 sites. -/
def Outward (i j : Nat) (x : Row) :=
  Fits x (first i j) (second i j) ∧ Edge x (1+↑(64*(i+2*j):Nat))

/-- Finite remainder of the parity clock during the Y to X loop. -/
def stripe (i j : Nat) : Train :=
  fun n => decide (i+n<2*(i+j+1) ∧ (i+n)%2=0)

/-- The Y to X loop, measured two ticks before each test. -/
def Homeward (i j : Nat) (x : Row) :=
  Fits x (stripe i j) (unary j) ∧ Edge x (129+↑(64*(3*i+2*j):Nat))

variable {i j n : Nat} {x : Row}

theorem start (i j : Nat) : Outward i j (install i j) :=
  ⟨initial i j,by
    have e := at_edge (.drain i j 0 (Nat.zero_le _))
    simpa only [mark,Nat.add_zero,Nat.sub_zero,Int.natCast_add,Int.natCast_one,launch,run]
      using e⟩

private theorem drop_first (l : n≤i) :
    drop (first i j) n=first (i-n) (j+n) := by
  funext k
  by_cases b : k≤i-n+1
  · rw [drop,first_drain i j _ (by omega),first_drain _ _ _ b]
    simp only [show n+k≤i ↔ k≤i-n by omega]
  obtain ⟨u,rfl⟩ : ∃ u, k=i-n+2+u := ⟨k-(i-n+2),by omega⟩
  rw [drop,show n+(i-n+2+u)=i+2+u by omega,first_back,first_back,
    show i-n+(j+n)=i+j by omega]

private theorem drop_second (l : n≤i) :
    drop (second i j) n=second (i-n) (j+n) := by
  funext k
  rw [drop,second_at,second_at]
  simp only [show n+k≤last i j ↔ k≤last (i-n) (j+n) by unfold last;omega]

theorem Outward.after (h : Outward i j x) (l : n≤i) :
    Outward (i-n) (j+n) (run x (64*n)) := by
  have b := h.1.after n
  rw [drop_first l,drop_second l] at b
  exact ⟨b,by rw [show (1:Int)+↑(64*((i-n)+2*(j+n)):Nat)=
    1+↑(64*(i+2*j):Nat)+↑(64*n:Nat) by omega];exact edge_after h.2 _⟩

theorem Outward.turn (h : Outward 0 j x) : Homeward 0 j (run x 128) := by
  have b := h.1.after 2
  have p : drop (first 0 j) 2=stripe 0 j := by
    funext k
    rw [drop,show 2+k=0+2+k by omega,first_back,stripe,Nat.zero_add k]
  have q : drop (second 0 j) 2=unary j := by
    funext k
    rw [drop,second_at,unary]
    simp only [show 2+k≤last 0 j ↔ k≤j by unfold last;omega]
  rw [p,q] at b
  exact ⟨b,by rw [show (129:Int)+↑(64*(3*0+2*j):Nat)=
    1+↑(64*(0+2*j):Nat)+↑(128:Nat) by omega];exact edge_after h.2 _⟩

theorem Homeward.after (h : Homeward i j x) (l : n≤j) :
    Homeward (i+n) (j-n) (run x (64*n)) := by
  have b := h.1.after n
  have p : drop (stripe i j) n=stripe (i+n) (j-n) := by
    funext k
    rw [drop,stripe,stripe,show i+n+(j-n)=i+j by omega,Nat.add_assoc i n k]
  have q : drop (unary j) n=unary (j-n) := by
    funext k
    simp only [drop,unary,show n+k≤j ↔ k≤j-n by omega]
  rw [p,q] at b
  exact ⟨b,by rw [show (129:Int)+↑(64*(3*(i+n)+2*(j-n)):Nat)=
    129+↑(64*(3*i+2*j):Nat)+↑(64*n:Nat) by omega];exact edge_after h.2 _⟩

theorem transfer (h : Outward i j x) :
    Homeward 0 (i+j) (run x (64*i+128)) := by
  have b := h.after (Nat.le_refl i)
  rw [Nat.sub_self,Nat.add_comm j] at b
  rw [run_add]
  exact b.turn

theorem round_trip (h : Outward i j x) :
    Homeward (i+j) 0 (run x (64*last i j)) := by
  have b := (transfer h).after (Nat.le_refl (i+j))
  rw [Nat.zero_add,Nat.sub_self,← run_add,show 64*i+128+64*(i+j)=64*last i j by
    unfold last;omega] at b
  exact b

theorem Homeward.fires (h : Homeward i j x) (t : Nat) :
    (detector false).fires (run x t) ↔ t=64*j+59 ∧ (i+j)%2=0 := by
  rw [h.1.event]
  simp only [stripe,unary,decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · rintro ⟨k,_,_,_,_,_⟩;omega
  rintro ⟨a,b⟩
  exact ⟨j,a,by omega,by omega,by omega,by omega⟩

theorem Outward.fires (h : Outward i j x) (t : Nat) :
    (detector false).fires (run x t) ↔ t=64*last i j+59 ∧ (i+j)%2=0 := by
  rw [h.1.event,← (initial i j).event,alarm_at]

end Rule30.Two.Transfer
