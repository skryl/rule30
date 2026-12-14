import Rule30.RoutingTape
import Rule30.Stride

/-!
The left context for a recurring three-cell gate. Every 13 ticks
it moves six sites left and supplies the same 19-cell command.
No sites to the right of the command are constrained here.
-/
namespace Rule30.Recurrent
open Rule30.Packet Plan.Packed Routing Routing.Op

def command : Op := ⟨13,19,280326,12⟩

set_option maxHeartbeats 4000000 in
theorem safe : command.Safe := by
  constructor <;> decide +kernel

def ring : Nat :=
  0x3e43ba886faf87f9bd8dbd8a6e058a124719add5a5f91bdd6050511da728bc6f9205c1ea36a2109ad27ee82a43840f31070768166126984db71f7f4a901c18a639e316b3b88698bc5fc4033339104d6a34f77cb45166604cd8b82a32986f8e1178198a837ad23d64624bbe0b641f3dc57f57eb4a6eb0e404be89a9b063e7150717d94f17e6062b68250cb39a7244f757d80d37f7a9b82f2912f42fa736861693aac411dcbfd42403bc7e61b79b00a9cc59b16893fdf1d57e238568b7f7bb1b596ee99d5b42f5a88dd1ffe7defbb1752af67789b447ef3b7fba4e8632466f8146ca0651fa2bcc54ca19d922065b96be6b624f3f2f742ed1baaecfeefe03acf1939ed3072894d1356cc4eb6529f71c5dc9ad3c38e4308a8b5782d615cc5907a6fe20fe266b4ff9e2e3e0b136854cdb1143f0c4e42a11a11374501c9d0bed27980f739a42e9669c70f661f669f80c24c238f606d9b3de8deecf9afe7ffdb9e34183aec85a26fa0582bb75c9c907a4a90ec918cd08eab09d06f437e3b7cd40ff2206e75ca8ba2c686a8146473fbf14f284452ff9944d98da8cd9da1ac3d5d53ca2cc395bb02dfc361f264ae7ae7cc9ff68c47268615fb48b9ec49327b4a2087e1c7b5b35cc3cf1484e81e3a3bd390efe98f60105d55d3a090c90f99aef12a4092c4c144c1b100c1bdb73c2a234749dc4cd00df5dcc73ae9712dbf4fcab8abbdec63b266fab79f7e583f3f31fd0bdb1c0e28825256adfcfc1b04278318441f1c1974977f85843df631b8e53218f5d0b00e1419fab86c0a4103d2fc2eaf89a3b950f07699018b7c84cf5255268eb11810ff691ec6c5f04b3d5f3d22d65d2700ba8afb5e1842b3b7653522fe38932ac4065adda57a4738af031d9aa0fdcce9237b7f997270289c5feace0c2831ed9225cd527b9f51e89329828c3111c23457a546ee23c927226445d35aa5089ec57726598929b66f05b70a403716bf0dc9ba960d61bc22dbbf0c43190a8bb6593a537a63c46a612664bf9a13c39ca38086ed63d8d160e68b5ac8820ccec63979e7781eae8d2fa3034e0c3f2b127be4bb0a8e49cba7901838af56145dd793e0e77abdc7dd88f5fcecde915b2c01339c77a6d0acf3e50bc8b1c9fe076079e500a2c594ae26612c64b24944278fc04661f47b12bf406988cecedf2b6ade61dc163ee6a81cdf137890452157e487bf108ceae9ba0af1afd70f39293d65af775a49c3762c146e1422bc604d4d596ba179d445fa24f8bc870ea72a7216c931e0f3b1f03498ee9ca0ed8728ebbef27cf28c58ce04e5d6f66fcb9b9959de64ac13003f4d54d9bede1de42c665dab7eda0e03760283fe02945397abb8f36ccf615fe254ce08466d3da29364ea9ea994a0b9870a4689c890c048485c95e945cfe7aefb5b51a24e4fc5f7b2f82f77c8202d36d3240c0f948b829e7587c134de801037c2469f17eb7df95a4fa6a41c799d5e5f31c3fc1896f6135b55b1e683c03e48adca0a0c80e84d484dba30cdb3fe9aea454bc0fa84530d8dba4b9ed86a0ff0c622b52b739ea5f822c6be4ce11db89892c33b3faecf491a1017af8262dbb4e35b29c8dcaed86c06e05ddcfb8f52b57110796db3bb0f74d8c6b5eeca0d33b0c2edac50a5f453eb7f883193e21c46d0150297ba2993e0f82deae98b439b589b04f71b03b0b692c7d979ceb9fef11504c15d010ae8c61efbe1660b9d2cb32fcaa6e3a4780567e048683b290e981ae76ce9b2dfc041a550374cd2d901089a94f222ee5496614add45a003842089b15ea1390de96e821c9008bf2cb5feba0c36a7b0bda0b6876d77b2e4ff70bc8f283a937f1c1e116625a8aa270220304a71afce25d89edf75bd5276f293dee11a6c47ea5c64d3e59dad950c6533476cf88ba0371037ba9700e3634319bd2cd7749bb64196f3e6b3ab3bd16d827e59825f8ec111cebe62f3ae69913b213ae0c167f674d130a4e9c42d42270ea0380048e3562c4a27ccb7a0b0cc689147e7f88bfaf927fad759d2a99e58a16503490756101f70a3947ad8b66acaac36be9c081b71eceede00ef6f4ed4ad74e4b2a645455c7b6764f489864065321fbfa38a3877e012d6e9facb34097d8e26ffdf897b71c83268949d476471b7cf2c234b485cf9202ed13038c5545cb1f97

def dock : Nat := 0x88e0dd4eb7dae3fa6305bb00c7ebaa74f1b48a661317dcc742d00d668d0b26ba6d64

def ground : Row := fun i =>
  if i < -272 then ring.testBit ((i+272)%12238).toNat
  else dock.testBit (i+272).toNat

theorem periodic (i : Int) (hi : i < -272) : ground (i-12238) = ground i := by
  rw [ground,ground,if_pos (by omega),if_pos hi,
    show (i-12238+272)%12238 = (i+272)%12238 by omega]

theorem present : command.Present ground := by
  have h : ∀ i : Fin 19, Nat.testBit 280326 i.val = dock.testBit (253+i.val) := by decide +kernel
  intro i hi
  change i < 19 at hi
  change Nat.testBit 280326 i = ground (-(19:Int)+i)
  rw [ground,if_neg (by omega),show (-19+(i:Int)+272).toNat = 253+i by omega]
  exact h ⟨i,hi⟩

private def sample := join 1 64 (ring >>> 12174) (join 1 12238 ring dock)

private theorem window : Has ground (-12574) 12581 sample := by
  have a : Has ground (-12574) 64 (ring >>> 12174) := by
    intro i hi
    rw [Nat.testBit_shiftRight,ground,if_pos (by omega),
      show ((-12574+(i:Int)+272)%12238).toNat=12174+i by omega]
  have b : Has ground (-12510) 12238 ring := by
    intro i hi
    rw [ground,if_pos (by omega),show ((-12510+(i:Int)+272)%12238).toNat=i by omega]
  have c : Has ground (-272) 279 dock := by
    intro i _
    rw [ground,if_neg (by omega),show (-272+(i:Int)+272).toNat = i by omega]
  exact a.append (b.append c)

/-- A finite command tape taken directly from the recurring background. -/
def prior (k : Nat) := sample >>> (12574-19*k)

theorem before {x : Row} (h : LeftEq x ground) (k : Nat) (room : 19*k ≤ 12574) :
    Has x (-19*(k:Int)) (19*k) (prior k) := by
  intro i hi
  rw [h _ (by omega),prior,Nat.testBit_shiftRight,window _ (by omega)]
  congr 1
  omega

private theorem near (i : Int) (lo : -12555 ≤ i) (hi : i < 0) :
    run ground 13 (i-6) = ground i := by
  have output := (window.after (m:=12555) 13 (by decide)).replace (m:=12555)
    (by decide) (b:=sample >>> 19) (by decide +kernel)
  have e := (output (i+12555).toNat (by omega)).symm
  rw [Nat.testBit_shiftRight,window _ (by omega),show -12574+↑(13:Nat)+↑(i+12555).toNat=i-6 by omega,
    show -12574+↑(19+(i+12555).toNat)=i by omega] at e
  exact e

theorem cycle : LeftEq (command.turn ground) ground := by
  have every (n : Nat) : ∀ i : Int, -n ≤ i → i < 0 → run ground 13 (i-6) = ground i := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i lo hi
      by_cases ok : -12555 ≤ i
      · exact near i ok hi
      have next : run ground 13 (i-6) = run ground 13 (i+12238-6) := by
        have e (x : Row) (j : Int) (t : Nat) :
            run (fun k => x (k-12238)) t j = run x t (j-12238) := by
          induction t generalizing j with
          | zero => rfl
          | succ t ih =>
            simp only [run,step,ih]
            congr 2 <;> omega
        rw [show i-6=i+12238-6-12238 by omega,← e]
        apply light_cone
        intro j _ hj
        exact periodic j (by omega)
      rw [next,ih _ (by omega) (by omega)]
      have h := periodic (i+12238) (by omega)
      symm
      rwa [show i+12238-12238 = i by omega] at h
  intro i hi
  change run ground 13 (i+13-19) = _
  rw [show i+13-19=i-6 by omega]
  exact every (-i).toNat i (by omega) hi

def turn (x : Row) : Row := fun i => run x 13 (i-6)

theorem left {x : Row} (h : LeftEq x ground) : LeftEq (turn x) ground := by
  have e := LeftEq.trans (shield safe (present.other h) h) cycle
  intro i hi
  have pass := e i hi
  change run x 13 (i+13-19) = _ at pass
  rwa [show i+13-19=i-6 by omega] at pass

end Rule30.Recurrent
